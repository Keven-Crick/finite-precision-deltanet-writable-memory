#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Offline read-only verifier for the finite-precision Gated DeltaNet writable memory artifact.

Verifies in < 15 s using Python 3.11+ stdlib and a C++20 compiler (no Lean required):
  1. Strict SHA256SUMS manifest and source_edits.json provenance (0 edited .lean files).
  2. Static Lean 4.37.0 hygiene (zero forbidden tokens, packages=[], 27/27 Audit.lean parity,
     11 + 4 + 12 anti-inflation decomposition, and 27/27 lean_mutants.json anchor checks).
  3. Live C++20 build and execution of cross.cpp (-O2 -std=c++20 -ffp-contract=off -fno-fast-math,
     with ASan+UBSan enabled when supported): 65,536/65,536 ordered byte pairs across all 3
     contraction orders and both state-update groupings, both zero-reset counterexamples
     (-2^-23, +2^-16), and all 8 exact rational capacity ratios (4.161544323 .. 9.125127997).
  4. Pure-Python stdlib SeedSequence + PCG64 reproduction of seed 0x362470 (row 5, col 35:
     154 -> 197 -> 0 at indices [15, 95, 99]; Fin 64 collision guard = 7,179 chunks / 459,456
     padded positions) and exhaustive BF16 SiLU direct-preimage check (471/511 direct, 40/40
     same-sign two-pulse decompositions).
  5. Full reconciliation against expected_output.json, lean_verification_receipt.json, and
     archived historical receipts in evidence/ (fenced as archived, not re-executed).
  6. 26 in-memory single-fault damaged-copy refusals (zero writes inside this directory).

Safe to run from any working directory (including /) on a 0555/0444 read-only tree.
Exit codes: 0 = PASS, 1 = check failed, 2 = damaged tree or missing C++20 compiler.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import tomllib
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
LEAN_VERSION = "4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
INIT_SHA256 = "b169f478e14243e0acc14d96a55f381b4b7627a1ee1d30266666311c75602c5c"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|bv_decide|unsafe|partial|opaque|implemented_by|"
    r"extern|csimp|reduceBool|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|"
    r"run_cmd|run_meta|initialize|elab|macro|Float|Mathlib)\b"
)

M32 = 0xFFFFFFFF
M64 = 0xFFFFFFFFFFFFFFFF
M128 = (1 << 128) - 1


class Failed(Exception):
    """Verification check failed (exit code 1)."""


class Missing(Exception):
    """Missing file, damaged manifest, or missing tool (exit code 2)."""


def need(cond: bool, msg: str, exc: type[Exception] = Failed) -> None:
    if not cond:
        raise exc(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_tree_bytes(root: Path) -> dict[str, bytes]:
    """Snapshot all files in root into an in-memory map (zero disk writes)."""
    tree: dict[str, bytes] = {}
    for p in sorted(root.rglob("*")):
        if p.is_file():
            rel = p.relative_to(root).as_posix()
            need("__pycache__" not in p.parts and p.suffix != ".pyc", f"stray bytecode file in tree: {rel}")
            tree[rel] = p.read_bytes()
    return tree


def get_bytes(tree: dict[str, bytes], rel: str) -> bytes:
    need(rel in tree, f"missing required file: {rel}", Missing)
    return tree[rel]


def get_text(tree: dict[str, bytes], rel: str) -> str:
    return get_bytes(tree, rel).decode("utf-8")


def get_json(tree: dict[str, bytes], rel: str) -> dict:
    try:
        obj = json.loads(get_text(tree, rel))
    except Exception as exc:
        raise Failed(f"malformed JSON in {rel}: {exc}") from exc
    need(isinstance(obj, dict), f"expected JSON object in {rel}")
    return obj


def strip_lean_comments(text: str) -> str:
    """Strip Lean line and nested block comments while preserving string literals."""
    out: list[str] = []
    at, depth = 0, 0
    outside = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
    inside = re.compile(r"/-|-/")
    while m := (inside if depth else outside).search(text, at):
        if not depth:
            out.append(text[at : m.end() if m[0][0] == '"' else m.start()])
        depth += {"/-": 1, "-/": -1}.get(m[0], 0)
        at = m.end()
    need(depth == 0, "unclosed Lean block comment")
    return "".join(out) + text[at:]


def parse_lean_module(text: str) -> tuple[str | None, tuple[str, ...], list[str], list[str]]:
    """Return (forbidden_token, imports, public_theorems, private_theorems)."""
    c = strip_lean_comments(text)
    hatch = FORBIDDEN_LEAN_RE.search(c)
    imps = tuple(re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", c, re.M))
    spaces: list[str] = []
    pub: list[str] = []
    priv: list[str] = []
    for ln in c.splitlines():
        s = ln.strip()
        if m := re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)", s):
            spaces.extend(m[1].split("."))
        elif m := re.match(r"^end\s+([A-Za-z_][A-Za-z0-9_.']*)", s):
            parts = m[1].split(".")
            if spaces[-len(parts) :] == parts:
                del spaces[-len(parts) :]
        elif m := re.match(
            r"^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable)\s+)*)(?:theorem|lemma)\s+([^\s:({\[]+)",
            s,
        ):
            q = ".".join(spaces + [m[2]]) if spaces else m[2]
            (priv if "private" in m[1] else pub).append(q)
    return (hatch[0] if hatch else None), imps, pub, priv


def parse_axioms_output(out: str) -> dict[str, list[str]]:
    rows = re.findall(
        r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        out,
    )
    need(len({n for n, _ in rows}) == len(rows), "duplicate theorem in #print axioms output")
    return {n: sorted(a.strip() for a in ax.split(",") if a.strip()) for n, ax in rows}


def check_manifest(tree: dict[str, bytes]) -> int:
    """Verify SHA256SUMS covers every file in tree with exact SHA-256 digests."""
    raw = get_text(tree, "SHA256SUMS")
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip()]
    need(bool(lines), "SHA256SUMS is empty", Missing)
    seen: set[str] = set()
    for ln in lines:
        parts = ln.split(None, 1)
        need(len(parts) == 2 and bool(re.fullmatch(r"[0-9a-f]{64}", parts[0])), f"malformed SHA256SUMS line: {ln[:80]}")
        digest, rel = parts[0], re.sub(r"^\./", "", parts[1])
        need(rel not in seen, f"duplicate SHA256SUMS entry: {rel}")
        seen.add(rel)
        actual = sha256_bytes(get_bytes(tree, rel))
        need(actual == digest, f"SHA-256 mismatch for {rel}: expected {digest}, got {actual}")
    extras = sorted(k for k in tree if k != "SHA256SUMS" and k not in seen)
    need(not extras, f"unhashed stray file(s) outside SHA256SUMS: {extras[:5]}")
    return len(seen)


def check_source_edits(tree: dict[str, bytes]) -> dict:
    """Verify source_edits.json records zero .lean edits and exact SHA-256 provenance."""
    se = get_json(tree, "source_edits.json")
    need(se.get("edited_lean_lines") == [], "source_edits.json must report empty edited_lean_lines")
    covered: set[str] = set()
    for rec in se.get("unchanged", []):
        rel = rec["file"]
        need(rel not in covered, f"duplicate file in source_edits.json: {rel}")
        covered.add(rel)
        need(sha256_bytes(get_bytes(tree, rel)) == rec["sha256"], f"source_edits.json unchanged SHA mismatch: {rel}")
    for rec in se.get("edited_other", []):
        rel = rec["file"]
        need(not rel.endswith(".lean"), f"source_edits.json lists edited .lean file: {rel}")
        need(rel not in covered, f"duplicate file in source_edits.json: {rel}")
        covered.add(rel)
        need(sha256_bytes(get_bytes(tree, rel)) == rec["sha256_after"], f"source_edits.json edited_other SHA mismatch: {rel}")
    for rec in se.get("added", []):
        rel = rec["file"]
        need(rel not in covered, f"duplicate file in source_edits.json: {rel}")
        covered.add(rel)
        need(sha256_bytes(get_bytes(tree, rel)) == rec["sha256"], f"source_edits.json added SHA mismatch: {rel}")
    expected_files = sorted(k for k in tree if k not in {"SHA256SUMS", "source_edits.json"})
    need(sorted(covered) == expected_files, f"source_edits.json coverage mismatch: {sorted(set(covered) ^ set(expected_files))[:5]}")
    return {"unchanged": len(se.get("unchanged", [])), "edited_other": len(se.get("edited_other", [])), "added": len(se.get("added", []))}


def check_static_lean_and_mutants(tree: dict[str, bytes], exp: dict) -> dict:
    """Static verification of lean/ package, 27/27 Audit.lean parity, decomposition, and 27 mutants."""
    ls = exp["lean_static"]
    need(get_text(tree, "lean/lean-toolchain") == f"leanprover/lean4:v{LEAN_VERSION}\n", "wrong lean/lean-toolchain")

    manifest = get_json(tree, "lean/lake-manifest.json")
    need(manifest.get("packages") == [], "lean/lake-manifest.json has non-empty packages")
    need(manifest.get("name") == "DeltaNetPort", f"unexpected lake-manifest.json name: {manifest.get('name')!r}")

    lake = tomllib.loads(get_text(tree, "lean/lakefile.toml"))
    need(lake.get("name") == "DeltaNetPort", f"unexpected lakefile.toml name: {lake.get('name')!r}")
    need(lake.get("defaultTargets") == ["Port", "Audit"], f"unexpected defaultTargets: {lake.get('defaultTargets')!r}")
    need(lake.get("leanOptions", {}).get("Elab", {}).get("async") is False, "lakefile.toml must set Elab.async = false")
    libs = [x.get("name") for x in lake.get("lean_lib", [])]
    need(libs == ["Port", "Audit"], f"unexpected lean_lib list: {libs!r}")

    port_txt = get_text(tree, "lean/Port.lean")
    audit_txt = get_text(tree, "lean/Audit.lean")
    need(sha256_bytes(port_txt.encode("utf-8")) == ls["port_lean_sha256"], "Port.lean SHA-256 mismatch")
    need(sha256_bytes(audit_txt.encode("utf-8")) == ls["audit_lean_sha256"], "Audit.lean SHA-256 mismatch")

    hatch_p, imps_p, pub_p, priv_p = parse_lean_module(port_txt)
    hatch_a, imps_a, pub_a, priv_a = parse_lean_module(audit_txt)
    need(hatch_p is None, f"forbidden token in Port.lean: {hatch_p}")
    need(hatch_a is None, f"forbidden token in Audit.lean: {hatch_a}")
    need(list(imps_p) == ["Init"], f"Port.lean imports must be ['Init'], got {list(imps_p)}")
    need(list(imps_a) == ["Port"], f"Audit.lean imports must be ['Port'], got {list(imps_a)}")
    need(not priv_p and not pub_a and not priv_a, "unexpected private or Audit.lean theorem declarations")

    audited = re.findall(r"^#print\s+axioms\s+(\S+)$", strip_lean_comments(audit_txt), re.M)
    need(len(audited) == len(set(audited)), "duplicate #print axioms entries in Audit.lean")
    need(len(pub_p) == 27 and audited == pub_p, f"Audit.lean parity mismatch: declared={len(pub_p)}, audited={len(audited)}")

    # Anti-inflation decomposition check: 11 general scalar + 4 guard/top-level + 12 concrete decide = 27
    decomp = ls["decomposition"]
    need(
        (decomp.get("general_scalar"), decomp.get("guard_and_toplevel"), decomp.get("concrete_decide")) == (11, 4, 12),
        f"unexpected theorem decomposition: {decomp}",
    )
    by_cat = ls["theorem_names_by_category"]
    cat_union = by_cat["general_scalar"] + by_cat["guard_and_toplevel"] + by_cat["concrete_decide"]
    need(
        len(by_cat["general_scalar"]) == 11
        and len(by_cat["guard_and_toplevel"]) == 4
        and len(by_cat["concrete_decide"]) == 12
        and set(cat_union) == set(pub_p)
        and len(cat_union) == 27,
        "theorem_names_by_category mismatch against Port.lean",
    )

    # Verify all 27 localized theorem mutants apply verbatim
    mut_doc = get_json(tree, "lean_mutants.json")
    muts = mut_doc.get("mutants", [])
    need(len(muts) == 27 and mut_doc.get("total_mutants") == 27, f"expected 27 mutants, got {len(muts)}")
    need(
        mut_doc.get("by_category") == {"general_scalar": 11, "guard_and_toplevel": 4, "concrete_decide": 12},
        f"mutant category counts mismatch: {mut_doc.get('by_category')}",
    )
    port_lines = port_txt.splitlines()
    seen_thms: set[str] = set()
    for m in muts:
        need(m["file"] == "Port.lean", f"unexpected mutant file: {m['file']}")
        ln_no = m["line"]
        need(1 <= ln_no <= len(port_lines), f"mutant {m['id']} line out of range: {ln_no}")
        line_str = port_lines[ln_no - 1]
        need(m["old"] in line_str and m["old"] != m["new"], f"mutant {m['id']} old anchor missing at Port.lean:{ln_no}")
        start_idx = m["theorem_start_line"] - 1
        end_idx = m["theorem_end_line"]
        need(0 <= start_idx < ln_no <= end_idx <= len(port_lines), f"mutant {m['id']} invalid theorem span")
        need(port_lines[start_idx].startswith("theorem "), f"mutant {m['id']} start line is not a theorem declaration")
        thm_name = "Port." + port_lines[start_idx].split()[1]
        need(thm_name == m["theorem"], f"mutant {m['id']} theorem name mismatch: {thm_name} vs {m['theorem']}")
        seen_thms.add(thm_name)
    need(seen_thms == set(pub_p), f"mutants do not cover all 27 theorems: missing {sorted(set(pub_p) - seen_thms)}")
    return {"theorems": 27, "decomposition": decomp, "mutants": 27}


def check_lean_receipt(tree: dict[str, bytes], exp: dict) -> dict:
    """Verify lean_verification_receipt.json consistency, Dual-ISA parity, and Lean file hashes."""
    rec = get_json(tree, "lean_verification_receipt.json")
    ls = exp["lean_static"]
    need((rec.get("verdict"), rec.get("disposition"), rec.get("exit_code"), rec.get("complete")) == ("PASS", "VERIFIED", 0, True),
         "lean_verification_receipt.json invalid verdict/disposition/exit_code/complete")
    need(rec.get("lean_version") == LEAN_VERSION and rec.get("lean_commit") == LEAN_COMMIT,
         "lean_verification_receipt.json Lean version/commit mismatch")
    need(rec.get("init_files_sha256") == INIT_SHA256, "lean_verification_receipt.json Init SHA-256 mismatch")
    need(rec.get("dependencies") == [] and rec.get("nonstandard_axioms") == [] and rec.get("forbidden_tokens_in_code") == [],
         "lean_verification_receipt.json reports dependencies, nonstandard axioms, or forbidden tokens")
    need(rec.get("leanchecker_fresh_pass") is True and rec.get("leanchecker_fresh_wall_s", 0) > 0,
         "lean_verification_receipt.json missing leanchecker --fresh pass")
    need(rec.get("total_theorems") == 27 and rec.get("audited_count") == 27, "lean_verification_receipt.json theorem count != 27")
    need(rec.get("theorem_decomposition") == ls["decomposition"], "lean_verification_receipt.json decomposition mismatch")
    need(rec.get("axioms_by_theorem") == ls["axioms_by_theorem"], "lean_verification_receipt.json axioms map mismatch")
    for thm, axs in rec["axioms_by_theorem"].items():
        need(set(axs) <= STANDARD_AXIOMS, f"nonstandard axiom in receipt for {thm}: {axs}")

    need(rec.get("lean_files_unchanged_since_settled_dual_isa") is True, "receipt marks Lean files changed")
    fhashes = rec.get("files_sha256", {})
    want_lean_files = {
        k[len("lean/") :]: sha256_bytes(v) for k, v in tree.items() if k.startswith("lean/")
    }
    need(fhashes == want_lean_files, f"lean_verification_receipt.json files_sha256 mismatch")

    runs = {r["isa"]: r for r in rec.get("settled_dual_isa_runs", []) if (r.get("verdict"), r.get("exit_code"), r.get("leanchecker_fresh")) == ("PASS", 0, True)}
    need(set(runs.keys()) == {"x86_64", "aarch64"}, "receipt missing settled x86_64 or aarch64 --fresh run")
    need(
        runs["x86_64"]["arch_normalized_checks_sha256"] == runs["aarch64"]["arch_normalized_checks_sha256"],
        "receipt Dual-ISA arch_normalized_checks_sha256 mismatch",
    )
    need(
        runs["x86_64"]["archive_sha256"] == runs["aarch64"]["archive_sha256"] == rec.get("settled_dual_isa_archive_sha256"),
        "receipt Dual-ISA archive_sha256 mismatch",
    )
    need(
        runs["x86_64"]["pairs"] == 65536 and runs["aarch64"]["pairs"] == 65536
        and runs["x86_64"]["mutations"] == 27 and runs["aarch64"]["mutations"] == 27,
        "receipt Dual-ISA pair/mutation counts mismatch",
    )
    return {"dual_isa_digest": runs["x86_64"]["arch_normalized_checks_sha256"][:16]}


def check_accounting_and_evidence(tree: dict[str, bytes], exp: dict) -> dict:
    """Verify accounting.log exact rational ratios and archived evidence/ integrity."""
    acct_txt = get_text(tree, "accounting.log")
    cc = exp["cpp_cross_check"]
    need(sha256_bytes(acct_txt.encode("utf-8")) == cc["accounting_log_sha256"], "accounting.log SHA-256 mismatch")

    lines = [ln.strip() for ln in acct_txt.splitlines() if ln.strip()]
    need(len(lines) == 9, f"expected 9 lines in accounting.log, got {len(lines)}")
    need(
        lines[0] == f"reset={cc['reset_hex']} random={cc['random_hex']} pairs={cc['ordered_pairs']} (three orders)",
        f"unexpected accounting.log header: {lines[0]!r}",
    )

    # Independently recompute all 8 Qwen/Qwen4-35B-A3B capacity ratios in exact rational arithmetic
    mr = exp["model_reference"]
    h = mr["linear_key_head_dim"] * mr["linear_value_head_dim"] * 4
    p = (mr["linear_key_head_dim"] - 1) * (mr["linear_value_head_dim"] - 4)
    n = mr["linear_layers"] * mr["linear_num_value_heads"]
    raw = h * n
    typed = mr["linear_num_value_heads"] * (mr["linear_key_head_dim"] - 1) * (20 * 120 + 4 * 124 + 6 * 112)
    lanes = n * 6 * 5
    shared = 2 * (mr["hidden_size"] * (8192 + 4096 + 4096 + 64) + 8192 * mr["linear_conv_kernel_dim"] + 128 + 64)
    conv = mr["linear_layers"] * 8192 * mr["linear_conv_kernel_dim"] * 2
    need(shared == cc["shared_controller_bytes"] == 67436928, "shared controller byte count mismatch")
    need(conv == cc["conv_state_bytes"] == 1966080, "conv state byte count mismatch")

    cpu_ev = get_json(tree, "evidence/cpu.json")
    live_sum = sum(cpu_ev["live"])
    need(live_sum == 80398476, f"evidence/cpu.json live occupancy sum mismatch: {live_sum}")

    recomputed = [
        ("matrix", h, p),
        ("port", raw, p * n),
        ("typed", raw, typed),
        ("native", 6 * raw, 6 * n * p),
        ("workspace", 6 * raw, lanes * 1024 * 3),
        ("records", 6 * raw, lanes * 1017 * 3),
        ("live", 6 * raw, live_sum),
        ("one-session", raw + shared + conv, typed),
    ]
    exp_rows = cc["accounting_rows"]
    need(len(exp_rows) == 8, "expected 8 accounting rows")
    for idx, ((lbl, num, den), row) in enumerate(zip(recomputed, exp_rows)):
        frac = Fraction(num, den)
        ratio_str = f"{num / den:.9f}"
        need(
            row["label"] == lbl
            and row["numerator_bytes"] == num
            and row["denominator_bytes"] == den
            and row["exact_fraction"] == f"{frac.numerator}/{frac.denominator}"
            and row["ratio_9dp"] == ratio_str,
            f"accounting row mismatch for {lbl}",
        )
        want_line = f"{lbl} {num} / {den} = {ratio_str}"
        need(lines[idx + 1] == want_line, f"accounting.log line {idx + 2} mismatch: {lines[idx + 1]!r} != {want_line!r}")

    # Nominal geometry-only density ratios
    need(Fraction(64 * p, h) == Fraction(3937, 256) and Fraction(128 * p, h) == Fraction(3937, 128), "geometry ratio mismatch")

    # Archived historical evidence/ integrity & scope fence
    ev = exp["archived_historical_evidence"]
    need(ev.get("re_executed_by_verifier") is False, "archived evidence must be marked re_executed_by_verifier=false")
    for rel, meta in ev["files"].items():
        need(sha256_bytes(get_bytes(tree, rel)) == meta["sha256"], f"archived evidence SHA mismatch: {rel}")

    ulp = get_json(tree, "evidence/ulp.json")
    need(ulp["contraction"] == -2.0**-23 and ulp["separate"] == 0.0, "evidence/ulp.json mismatch")
    chunk = get_json(tree, "evidence/chunk.json")
    need(
        chunk["unsafe"]["wrong"] == 6820
        and chunk["unsafe"]["positions"] == 512
        and chunk["guard"]["wrong"] == 0
        and chunk["guard"]["positions"] == 2560
        and chunk["single"]["wrong"] == 0,
        "evidence/chunk.json mismatch",
    )
    kill = get_json(tree, "evidence/kill.json")
    need(
        kill["fla"] is False
        and kill["tf32"] is False
        and kill["prefill"]["wrong"] == 3526
        and kill["prefill"]["rounded"] == 0
        and kill["prefill"]["final_wrong"] == 0
        and kill["reset"]["wrong"] == 15872
        and kill["guarded"]["padded"] == 459456
        and kill["guarded"]["wrong"] == 0
        and kill["prefill"]["first"]["index"] == 99
        and kill["prefill"]["first"]["row"] == 5
        and kill["prefill"]["first"]["col"] == 35
        and kill["prefill"]["first"]["old"] == 197
        and kill["prefill"]["first"]["expected"] == 0
        and kill["prefill"]["first"]["got"] == 2.0**-16,
        "evidence/kill.json mismatch",
    )
    burst_txt = get_text(tree, "evidence/burst.log")
    need("'bad_tokens': 5814" in burst_txt and "'bad_tokens': 0" in burst_txt and "'n': 65536" in burst_txt,
         "evidence/burst.log mismatch")
    return {"ratios": 8, "archived_evidence_files": len(ev["files"])}


# ------------------------------------------------------------------ pure-Python PCG64 & BF16 SiLU

def _seed_sequence_generate_state(entropy: int, n_words: int = 8) -> list[int]:
    """Bit-exact NumPy SeedSequence (mix_entropy + generate_state) in pure stdlib Python."""
    words: list[int] = []
    v = entropy
    while v > 0 or not words:
        words.append(v & M32)
        v >>= 32
    hc = 0x43B0D7E5

    def hashmix(val: int) -> int:
        nonlocal hc
        val ^= hc
        hc = (hc * 0x931E8875) & M32
        val = (val * hc) & M32
        return val ^ (val >> 16)

    def mix(x: int, y: int) -> int:
        res = ((0xCA01F9DD * x) - (0x4973F715 * y)) & M32
        return res ^ (res >> 16)

    pool = [hashmix(words[i] if i < len(words) else 0) for i in range(4)]
    for i_src in range(4):
        for i_dst in range(4):
            if i_src != i_dst:
                pool[i_dst] = mix(pool[i_dst], hashmix(pool[i_src]))
    for i_src in range(4, len(words)):
        for i_dst in range(4):
            pool[i_dst] = mix(pool[i_dst], hashmix(words[i_src]))

    sc = 0x8B51F9DD
    out: list[int] = []
    for i in range(n_words):
        dv = pool[i & 3] ^ sc
        sc = (sc * 0x58F38DED) & M32
        dv = (dv * sc) & M32
        out.append(dv ^ (dv >> 16))
    return out


class PurePCG64:
    """Bit-exact NumPy PCG64 (pcg_setseq_128_xsl_rr_64_random_r) in pure stdlib Python."""

    MULT = (2549297995355413924 << 64) | 4865540595714422341

    def __init__(self, seed: int):
        w = _seed_sequence_generate_state(seed, 8)
        u64 = [w[2 * k] | (w[2 * k + 1] << 32) for k in range(4)]
        initstate = (u64[0] << 64) | u64[1]
        initseq = (u64[2] << 64) | u64[3]
        self.state = 0
        self.inc = ((initseq << 1) | 1) & M128
        self._step()
        self.state = (self.state + initstate) & M128
        self._step()
        self.has_uint32 = False
        self.uinteger = 0

    def _step(self) -> None:
        self.state = (self.state * self.MULT + self.inc) & M128

    def next_uint64(self) -> int:
        self._step()
        st = self.state
        x = ((st >> 64) ^ st) & M64
        rot = st >> 122
        return ((x >> rot) | (x << ((-rot) & 63))) & M64

    def next_uint32(self) -> int:
        if self.has_uint32:
            self.has_uint32 = False
            return self.uinteger
        v = self.next_uint64()
        self.uinteger = v >> 32
        self.has_uint32 = True
        return v & M32

    def integers_lemire_uint32(self, bound: int, size: int) -> list[int]:
        thresh = ((-bound) & M32) % bound
        out: list[int] = []
        for _ in range(size):
            m = self.next_uint32() * bound
            lo = m & M32
            if lo < bound:
                while lo < thresh:
                    m = self.next_uint32() * bound
                    lo = m & M32
            out.append(m >> 32)
        return out

    def integers_0_256_uint8(self, count: int) -> list[int]:
        out: list[int] = []
        bcnt = 0
        bbuf = 0
        for _ in range(count):
            if bcnt == 0:
                bbuf = self.next_uint32()
                bcnt = 4
            out.append(bbuf & 0xFF)
            bbuf >>= 8
            bcnt -= 1
        return out


def check_pcg64_witness(exp: dict) -> dict:
    """Pure-Python PCG64 seed 0x362470 witness & Fin 64 guard schedule check."""
    w = exp["pcg64_witness"]
    pcg = PurePCG64(w["seed_int"])
    rows = pcg.integers_lemire_uint32(w["row_domain"], w["num_rows"])
    vals_100 = pcg.integers_0_256_uint8(100 * w["payload_cols"])
    idxs = [i for i in range(100) if rows[i] == w["target_row"]]
    col_vals = [vals_100[i * w["payload_cols"] + w["target_col"]] for i in idxs]
    need(idxs == w["indices_in_first_100"], f"PCG64 row-5 indices mismatch: {idxs}")
    need(col_vals == w["col35_values"], f"PCG64 row-5 col-35 values mismatch: {col_vals}")
    need(idxs[0] // 64 == 0 and idxs[1] // 64 == 1 and idxs[2] // 64 == 1, "expected collision in chunk 1")

    chunks = 0
    seen: set[int] = set()
    for r in rows:
        if r in seen or len(seen) == 64:
            chunks += 1
            seen = {r}
        else:
            seen.add(r)
    if seen:
        chunks += 1
    padded = chunks * 64
    need(chunks == w["fin64_guard_chunks"] and padded == w["fin64_guard_padded_positions"],
         f"Fin 64 guard mismatch: chunks={chunks}, padded={padded}")
    return {"indices": idxs, "values": col_vals, "chunks": chunks, "padded": padded}


def _bf16(x: float) -> float:
    w = struct.unpack("<I", struct.pack("<f", x))[0]
    w = (w + 32767 + ((w >> 16) & 1)) & 0xFFFF0000
    return struct.unpack("<f", struct.pack("<I", w))[0]


def check_bf16_silu_preimages(exp: dict) -> dict:
    """Exhaustive pure-Python enumeration of BF16 SiLU direct preimages for d/1024, d in [-255..255]."""
    s = exp["bf16_silu_preimages"]
    targets = {_bf16(d / 1024.0): d for d in range(-255, 256)}
    hit: set[int] = set()
    for b in range(0x10000):
        if (b & 0x7F80) == 0x7F80:
            continue
        x = struct.unpack("<f", struct.pack("<I", b << 16))[0]
        y = (0.0 if x < 0 else x) if abs(x) > 30.0 else x / (1.0 + math.exp(-x))
        yb = _bf16(y)
        if yb in targets:
            hit.add(targets[yb])
    missing = sorted(set(range(-255, 256)) - hit)
    two_pulse = sum(
        1
        for d in missing
        if any((a in hit and (d - a) in hit and a * (d - a) > 0) for a in range(min(0, d) + 1, max(0, d)))
    )
    need(len(hit) == s["direct_preimages"] == 471, f"BF16 SiLU direct preimages={len(hit)} != 471")
    need(len(missing) == s["non_direct_increments"] == 40 and two_pulse == 40,
         f"BF16 SiLU two-pulse mismatch: missing={len(missing)}, covered={two_pulse}")
    return {"direct": len(hit), "two_pulse": two_pulse}


# ------------------------------------------------------------------ live C++20 checker

def find_cxx() -> str:
    for cand in ("g++", "c++", "clang++"):
        path = shutil.which(cand)
        if path and os.access(path, os.X_OK):
            return path
    raise Missing("no C++20 compiler (g++, c++, or clang++) found on PATH")


def run_cpp_cross_check(tree: dict[str, bytes], work: Path) -> dict:
    """Compile and execute cross.cpp in a private temp dir and verify stdout == accounting.log."""
    cxx = find_cxx()
    cdir = work / "cpp_check"
    cdir.mkdir(parents=True, exist_ok=True)
    src = cdir / "cross.cpp"
    exe = cdir / "cross"
    src.write_bytes(get_bytes(tree, "cross.cpp"))

    base_flags = ["-std=c++20", "-O2", "-g", "-ffp-contract=off", "-fno-fast-math"]
    san_flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]

    sanitizers_enabled = True
    r = subprocess.run([cxx, *base_flags, *san_flags, str(src), "-o", str(exe)], capture_output=True, text=True)
    if r.returncode != 0:
        sanitizers_enabled = False
        r = subprocess.run([cxx, *base_flags, str(src), "-o", str(exe)], capture_output=True, text=True)
        need(r.returncode == 0, f"failed to compile cross.cpp with {cxx}: {r.stderr[-600:]}")

    run_env = dict(os.environ)
    if sanitizers_enabled:
        run_env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
        run_env["UBSAN_OPTIONS"] = "halt_on_error=1"
    p = subprocess.run([str(exe)], cwd=str(cdir), env=run_env, capture_output=True, text=True)
    need(p.returncode == 0, f"cross.cpp execution failed (rc={p.returncode}): {(p.stdout + p.stderr)[-600:]}")
    want = get_text(tree, "accounting.log")
    need(p.stdout == want, f"cross.cpp stdout differs from accounting.log:\nGOT:\n{p.stdout}\nWANT:\n{want}")
    return {"compiler": Path(cxx).name, "sanitizers_enabled": sanitizers_enabled, "pairs": 65536, "orders": 3}


# ------------------------------------------------------------------ full static check + 26 damaged-copy refusals

def verify_static_tree(tree: dict[str, bytes], *, check_sha: bool = True) -> dict:
    """Run all static checks on an in-memory snapshot of repro/."""
    manifest_n = check_manifest(tree) if check_sha else 0
    edits_info = check_source_edits(tree)
    exp = get_json(tree, "expected_output.json")
    lean_info = check_static_lean_and_mutants(tree, exp)
    receipt_info = check_lean_receipt(tree, exp)
    acct_info = check_accounting_and_evidence(tree, exp)
    return {
        "manifest_files": manifest_n,
        "source_edits": edits_info,
        "lean_static": lean_info,
        "receipt": receipt_info,
        "accounting": acct_info,
    }


def _rehash_tree(tree: dict[str, bytes]) -> dict[str, bytes]:
    """Recompute SHA256SUMS inside a mutated in-memory copy so semantic checks (not just manifest) are exercised."""
    out = dict(tree)
    lines = [f"{sha256_bytes(out[k])}  {k}" for k in sorted(out) if k != "SHA256SUMS"]
    out["SHA256SUMS"] = ("\n".join(lines) + "\n").encode("utf-8")
    return out


def _sync_source_edits(tree: dict[str, bytes], rel: str) -> dict[str, bytes]:
    """Update one file's SHA inside source_edits.json in an in-memory mutated copy to isolate downstream checks."""
    out = dict(tree)
    se = json.loads(out["source_edits.json"].decode("utf-8"))
    new_h = sha256_bytes(out[rel])
    for bucket, key in (("unchanged", "sha256"), ("edited_other", "sha256_after"), ("added", "sha256")):
        for item in se.get(bucket, []):
            if item["file"] == rel:
                item[key] = new_h
    out["source_edits.json"] = (json.dumps(se, indent=2) + "\n").encode("utf-8")
    return _rehash_tree(out)


def _sync_lean_receipt_hash(tree: dict[str, bytes], rel: str) -> dict[str, bytes]:
    out = _sync_source_edits(tree, rel)
    rec = json.loads(out["lean_verification_receipt.json"].decode("utf-8"))
    if rel.startswith("lean/"):
        rec["files_sha256"][rel[len("lean/") :]] = sha256_bytes(out[rel])
    out["lean_verification_receipt.json"] = (json.dumps(rec, indent=2) + "\n").encode("utf-8")
    return _sync_source_edits(out, "lean_verification_receipt.json")


def _sync_expected_hash(tree: dict[str, bytes], rel: str) -> dict[str, bytes]:
    out = _sync_lean_receipt_hash(tree, rel)
    exp = json.loads(out["expected_output.json"].decode("utf-8"))
    if rel == "lean/Port.lean":
        exp["lean_static"]["port_lean_sha256"] = sha256_bytes(out[rel])
    elif rel == "lean/Audit.lean":
        exp["lean_static"]["audit_lean_sha256"] = sha256_bytes(out[rel])
    elif rel == "accounting.log":
        exp["cpp_cross_check"]["accounting_log_sha256"] = sha256_bytes(out[rel])
    elif rel.startswith("evidence/"):
        exp["archived_historical_evidence"]["files"][rel]["sha256"] = sha256_bytes(out[rel])
    out["expected_output.json"] = (json.dumps(exp, indent=2) + "\n").encode("utf-8")
    return _sync_source_edits(out, "expected_output.json")


def run_damaged_copy_refusals(base_tree: dict[str, bytes]) -> int:
    """Execute 26 genuine single-fault in-memory damaged-copy refusals (zero disk writes)."""

    def mutate_json(rel: str, fn, *, sync_all: bool = True) -> dict[str, bytes]:
        cp = dict(base_tree)
        obj = json.loads(cp[rel].decode("utf-8"))
        fn(obj)
        cp[rel] = (json.dumps(obj, indent=2) + "\n").encode("utf-8")
        return _sync_source_edits(cp, rel) if sync_all else cp

    def mutate_text(rel: str, fn, *, sync_exp: bool = True) -> dict[str, bytes]:
        cp = dict(base_tree)
        cp[rel] = fn(cp[rel].decode("utf-8")).encode("utf-8")
        return _sync_expected_hash(cp, rel) if sync_exp else cp

    def drop_key(k: str) -> dict[str, bytes]:
        cp = dict(base_tree)
        cp.pop(k)
        return cp

    def add_stray() -> dict[str, bytes]:
        cp = dict(base_tree)
        cp["stray_unhashed.txt"] = b"stray\n"
        return cp

    def flip_manifest_digest() -> dict[str, bytes]:
        cp = dict(base_tree)
        txt = cp["SHA256SUMS"].decode("utf-8")
        cp["SHA256SUMS"] = txt.replace(txt[0], "f" if txt[0] != "f" else "0", 1).encode("utf-8")
        return cp

    faults: list[tuple[str, dict[str, bytes]]] = [
        ("F01_missing_SHA256SUMS", drop_key("SHA256SUMS")),
        ("F02_corrupt_SHA256SUMS_digest", flip_manifest_digest()),
        ("F03_stray_unhashed_file", add_stray()),
        ("F04_source_edits_nonempty_lean", mutate_json("source_edits.json", lambda o: o["edited_lean_lines"].append({"file": "lean/Port.lean", "line": 1}), sync_all=False)),
        ("F05_source_edits_cross_sha_mismatch", mutate_json("source_edits.json", lambda o: o["edited_other"][0].__setitem__("sha256_after", "0" * 64), sync_all=False)),
        ("F06_port_lean_sorry", mutate_text("lean/Port.lean", lambda t: t.replace("by decide", "by sorry", 1))),
        ("F07_port_lean_axiom", mutate_text("lean/Port.lean", lambda t: t + "\naxiom cheat : False\n")),
        ("F08_port_lean_native_decide", mutate_text("lean/Port.lean", lambda t: t.replace("by decide", "by native_decide", 1))),
        ("F09_port_lean_mathlib_import", mutate_text("lean/Port.lean", lambda t: "import Mathlib\n" + t)),
        ("F10_wrong_lean_toolchain", mutate_text("lean/lean-toolchain", lambda _: "leanprover/lean4:v4.36.0\n")),
        ("F11_lake_manifest_external_dep", mutate_json("lean/lake-manifest.json", lambda o: o["packages"].append({"name": "mathlib"}))),
        ("F12_lakefile_wrong_name", mutate_text("lean/lakefile.toml", lambda t: t.replace("DeltaNetPort", "WrongPkgName"))),
        ("F13_audit_lean_missing_theorem", mutate_text("lean/Audit.lean", lambda t: t.replace("#print axioms Port.guarded\n", ""))),
        ("F14_audit_lean_duplicate_theorem", mutate_text("lean/Audit.lean", lambda t: t + "#print axioms Port.guarded\n")),
        ("F15_mutants_missing_entry", mutate_json("lean_mutants.json", lambda o: o["mutants"].pop())),
        ("F16_mutants_bad_anchor", mutate_json("lean_mutants.json", lambda o: o["mutants"][0].__setitem__("old", "NONEXISTENT_ANCHOR"))),
        ("F17_receipt_verdict_fail", mutate_json("lean_verification_receipt.json", lambda o: o.__setitem__("verdict", "FAIL"))),
        ("F18_receipt_nonstandard_axiom", mutate_json("lean_verification_receipt.json", lambda o: o["nonstandard_axioms"].append("sorryAx"))),
        ("F19_receipt_fresh_false", mutate_json("lean_verification_receipt.json", lambda o: o.__setitem__("leanchecker_fresh_pass", False))),
        ("F20_receipt_dual_isa_mismatch", mutate_json("lean_verification_receipt.json", lambda o: o["settled_dual_isa_runs"][1].__setitem__("arch_normalized_checks_sha256", "0" * 64))),
        ("F21_receipt_port_hash_mismatch", mutate_json("lean_verification_receipt.json", lambda o: o["files_sha256"].__setitem__("Port.lean", "0" * 64))),
        ("F22_expected_onesession_ratio", mutate_json("expected_output.json", lambda o: o["cpp_cross_check"]["accounting_rows"][-1].__setitem__("ratio_9dp", "4.161544323"))),
        ("F23_expected_decomp_inflated", mutate_json("expected_output.json", lambda o: o["lean_static"]["decomposition"].__setitem__("general_scalar", 12))),
        ("F24_accounting_log_pairs_tampered", mutate_text("accounting.log", lambda t: t.replace("pairs=65536", "pairs=65535"))),
        ("F25_evidence_cpu_live_tampered", mutate_text("evidence/cpu.json", lambda t: t.replace("41181120", "41181119"))),
        ("F26_evidence_kill_witness_tampered", mutate_text("evidence/kill.json", lambda t: t.replace("1.52587890625e-05", "0.0"))),
    ]
    # Rehash F04/F05 so source_edits.json check (not manifest) rejects them
    faults = [
        (name, _rehash_tree(cp) if name in {"F04_source_edits_nonempty_lean", "F05_source_edits_cross_sha_mismatch"} else cp)
        for name, cp in faults
    ]

    refused = 0
    for name, damaged in faults:
        try:
            verify_static_tree(damaged, check_sha=True)
        except (Failed, Missing):
            refused += 1
        else:
            raise Failed(f"damaged-copy control {name} was NOT refused!")
    need(refused == len(faults) and refused >= 22, f"expected >= 22 refusals, got {refused}")
    return refused


def run_all() -> tuple[dict, list[str]]:
    t0 = time.monotonic()
    tree = load_tree_bytes(ROOT)
    static_res = verify_static_tree(tree, check_sha=True)
    exp = get_json(tree, "expected_output.json")

    with tempfile.TemporaryDirectory(prefix="deltanet-port-verify-") as td:
        cpp_res = run_cpp_cross_check(tree, Path(td))

    pcg_res = check_pcg64_witness(exp)
    silu_res = check_bf16_silu_preimages(exp)
    refused_n = run_damaged_copy_refusals(tree)
    wall = round(time.monotonic() - t0, 2)

    lines = [
        f"SHA256SUMS + source_edits.json: {static_res['manifest_files']} hashed files OK, 0 edited .lean files",
        "static Lean 4.37.0 hygiene: packages=[], 27/27 Audit.lean parity (11 general scalar + 4 guard/top-level + 12 concrete decide), 27/27 mutants anchored",
        f"lean_verification_receipt.json: Dual-ISA x86_64 == aarch64 --fresh Audit OK (norm SHA {static_res['receipt']['dual_isa_digest']}...)",
        f"C++20 cross.cpp ({cpp_res['compiler']}, sanitizers={'ASan+UBSan' if cpp_res['sanitizers_enabled'] else 'off'}): 65,536/65,536 pairs x 3 orders, -2^-23 & +2^-16, 8/8 exact ratios (4.161544323 .. 9.125127997)",
        f"pure-Python PCG64 0x362470: row 5 col 35 indices {pcg_res['indices']} -> {pcg_res['values']}; Fin 64 guard = {pcg_res['chunks']} chunks ({pcg_res['padded']} padded positions)",
        f"pure-Python BF16 SiLU: {silu_res['direct']}/511 direct preimages + {silu_res['two_pulse']}/40 same-sign two-pulse decompositions",
        f"archived historical evidence/: {static_res['accounting']['archived_evidence_files']}/5 receipts hash-verified (fenced as archived, not re-executed)",
        f"in-memory single-fault damaged-copy refusals: {refused_n}/{refused_n} refused (0 writes inside repro/)",
    ]
    summary = {
        "verdict": "PASS",
        "exit_code": 0,
        "isa": platform.machine(),
        "wall_s": wall,
        "static": static_res,
        "cpp": cpp_res,
        "pcg64": pcg_res,
        "bf16_silu": silu_res,
        "damaged_copy_refusals": refused_n,
    }
    return summary, lines


def main() -> int:
    try:
        summary, lines = run_all()
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    except Missing as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    print(f"PASS verify_all ({summary['isa']}, {summary['wall_s']:.2f} s)")
    for ln in lines:
        print("  " + ln)
    return 0


if __name__ == "__main__":
    sys.exit(main())
