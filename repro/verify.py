#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Full offline read-only verifier, including live Lean 4.37.0 build, --fresh Audit, and 27/27 mutants.

Usage:
  python3 -I -B verify.py                                    # run verify_all.py checks (< 15 s)
  python3 -I -B verify.py --with-lean                        # + live Lean 4.37.0 build, axioms, --fresh Audit, refusals, 27/27 mutants
  python3 -I -B verify.py --with-lean --toolchain DIR        # use explicit Lean 4.37.0 DIR or DIR/bin (no ambient PATH fallback)

Read-only safe: nothing is written inside this directory (0555/0444 safe, invokable from /).
Exit codes: 0 = PASS, 1 = check failed, 2 = missing tool, bad --toolchain, or usage error.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

try:
    import resource
except ImportError:  # pragma: no cover - non-POSIX fallback
    resource = None

sys.dont_write_bytecode = True

_va_spec = importlib.util.spec_from_file_location("verify_all", Path(__file__).resolve().with_name("verify_all.py"))
va = importlib.util.module_from_spec(_va_spec)
_va_spec.loader.exec_module(va)

ROOT = va.ROOT
Failed = va.Failed
Missing = va.Missing
need = va.need

POLLUTED_ENV_VARS = ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH")
STACK_BYTES = 256 * 1024 * 1024  # 256 MiB stack ceiling when permitted by OS hard limit

PLANTED_FALSE_SRC = """import Lean
import Port
open Lean Elab Command
run_cmd liftCoreM <| withOptions (debug.skipKernelTC.set · true) <|
  addDecl (.thmDecl {
    name := `planted_false,
    levelParams := [],
    type := mkConst ``False,
    value := mkConst ``True.intro
  })
"""

NON_SEMANTIC_ERR_RE = re.compile(
    r"unknown|unexpected|timeout|recursion|out of memory|stack overflow|no such file",
    re.I,
)


def _raise_stack_safely() -> None:
    """Safely raise RLIMIT_STACK where POSIX resource limits allow it."""
    if resource is None or not hasattr(resource, "RLIMIT_STACK"):
        return
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        if soft == resource.RLIM_INFINITY:
            return
        target = STACK_BYTES if hard == resource.RLIM_INFINITY else min(hard, max(soft, STACK_BYTES))
        if target > soft:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    except (OSError, ValueError):
        pass


def _clean_rmtree(path: Path) -> None:
    if not path.exists():
        return
    for cur, _dirs, files in os.walk(path):
        try:
            os.chmod(cur, 0o700)
        except OSError:
            pass
        for fname in files:
            try:
                os.chmod(os.path.join(cur, fname), 0o600)
            except OSError:
                pass
    shutil.rmtree(path, ignore_errors=True)


def _writable_copy(src: Path, dst: Path) -> Path:
    shutil.copytree(src, dst)
    for cur, _dirs, files in os.walk(dst):
        os.chmod(cur, 0o700)
        for fname in files:
            os.chmod(os.path.join(cur, fname), 0o600)
    return dst


def clean_lean_env(extra_bin: Path | None = None, threads: int = 2) -> dict[str, str]:
    env = dict(os.environ)
    for k in POLLUTED_ENV_VARS:
        env.pop(k, None)
    if extra_bin is not None:
        env["PATH"] = f"{extra_bin}{os.pathsep}{env.get('PATH', '')}"
    env["LEAN_NUM_THREADS"] = str(max(1, threads))
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["NO_COLOR"] = "1"
    env["LC_ALL"] = "C"
    return env


def _run_tool(cmd: list[str], *, cwd: Path, env: dict[str, str], raise_missing: bool = False) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            preexec_fn=_raise_stack_safely if os.name == "posix" else None,
        )
    except OSError as exc:
        if raise_missing:
            raise Missing(f"failed to execute {cmd[0]}: {exc}") from exc
        raise Failed(f"failed to execute {cmd[0]}: {exc}") from exc


def validate_toolchain_upfront(toolchain_arg: str | None, threads: int) -> dict[str, str]:
    """Fail-closed upfront validation of Lean 4.37.0 toolchain (< 0.5 s, exit 2 on failure).

    When --toolchain DIR is provided, NEVER falls back to ambient PATH.
    """
    tc_cwd = ROOT / "lean"
    need(tc_cwd.is_dir() and (tc_cwd / "lean-toolchain").is_file(), "missing lean/lean-toolchain directory", Missing)

    extra_bin: Path | None = None
    if toolchain_arg is not None:
        tc = Path(toolchain_arg).expanduser().resolve()
        need(tc.is_dir(), f"--toolchain directory does not exist: {tc}", Missing)
        cand = (tc / "bin") if (tc / "bin").is_dir() else tc
        need(cand.is_dir(), f"--toolchain bin directory does not exist: {cand}", Missing)
        for tool in ("lean", "lake"):
            exe = cand / tool
            need(exe.is_file(), f"--toolchain missing required binary {tool!r} in {cand}", Missing)
            need(os.access(exe, os.X_OK), f"--toolchain binary {exe} is not executable", Missing)
        lean_exe = cand / "lean"
        lake_exe = cand / "lake"
        extra_bin = cand
        env = clean_lean_env(extra_bin=cand, threads=threads)
    else:
        env = clean_lean_env(extra_bin=None, threads=threads)
        lean_found = shutil.which("lean", path=env.get("PATH", ""))
        lake_found = shutil.which("lake", path=env.get("PATH", ""))
        need(lean_found is not None, f"no executable 'lean' on PATH; pass --toolchain DIR for Lean {va.LEAN_VERSION}", Missing)
        need(lake_found is not None, f"no executable 'lake' on PATH; pass --toolchain DIR for Lean {va.LEAN_VERSION}", Missing)
        lean_exe = Path(lean_found)
        lake_exe = Path(lake_found)
        need(os.access(lean_exe, os.X_OK), f"'lean' at {lean_exe} is not executable", Missing)
        need(os.access(lake_exe, os.X_OK), f"'lake' at {lake_exe} is not executable", Missing)

    ver = _run_tool([str(lean_exe), "--version"], cwd=tc_cwd, env=env, raise_missing=True)
    need(
        ver.returncode == 0
        and f"version {va.LEAN_VERSION}," in ver.stdout
        and va.LEAN_COMMIT[:12] in ver.stdout,
        f"requires Lean {va.LEAN_VERSION} (commit {va.LEAN_COMMIT[:12]}); got rc={ver.returncode}: {(ver.stdout + ver.stderr).strip()[:200]}",
        Missing,
    )

    pref = _run_tool([str(lean_exe), "--print-prefix"], cwd=tc_cwd, env=env, raise_missing=True)
    prefix_str = pref.stdout.strip()
    need(pref.returncode == 0 and bool(prefix_str), f"lean --print-prefix failed: {(pref.stdout + pref.stderr).strip()[:200]}", Missing)
    prefix = Path(prefix_str).expanduser().resolve()
    need(prefix.is_dir(), f"lean --print-prefix returned non-directory: {prefix}", Missing)
    lc_exe = prefix / "bin/leanchecker"
    need(lc_exe.is_file() and os.access(lc_exe, os.X_OK), f"missing executable leanchecker at {lc_exe}", Missing)

    return {
        "lean": str(lean_exe),
        "lake": str(lake_exe),
        "extra_bin": str(extra_bin) if extra_bin is not None else "",
        "prefix": str(prefix),
        "version": ver.stdout.strip(),
    }


def _init_sha256(prefix: Path) -> str:
    lib = prefix / "lib/lean"
    if not lib.is_dir():
        return ""
    h = va.hashlib.sha256()
    for p in sorted(lib.glob("Init*")) + sorted((lib / "Init").rglob("*.olean*")):
        if p.is_file():
            h.update(p.relative_to(prefix).as_posix().encode("utf-8") + b"\0" + va.hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def verify_lean_live(tc: dict[str, str], work: Path, threads: int) -> dict:
    """Build repro/lean/ in a temp dir, check axioms, run --fresh Audit, refusal probes, and 27/27 mutants."""
    pkg = _writable_copy(ROOT / "lean", work / "lean_pkg")
    extra_bin = Path(tc["extra_bin"]) if tc["extra_bin"] else None
    env = clean_lean_env(extra_bin=extra_bin, threads=threads)
    lake_exe = tc["lake"]

    receipt = json.loads((ROOT / "lean_verification_receipt.json").read_text(encoding="utf-8"))
    mut_doc = json.loads((ROOT / "lean_mutants.json").read_text(encoding="utf-8"))

    # 1. lake --wfail build
    t0 = time.monotonic()
    r_build = _run_tool([lake_exe, "--wfail", "build"], cwd=pkg, env=env)
    w_build = round(time.monotonic() - t0, 2)
    comb_build = r_build.stdout + r_build.stderr
    need(r_build.returncode == 0, f"lake --wfail build failed (rc={r_build.returncode}):\n{comb_build[-1200:]}")
    need("warning:" not in comb_build.lower(), f"lake --wfail build emitted warning(s):\n{comb_build[-800:]}")

    # 2. #print axioms parity against lean_verification_receipt.json
    t0 = time.monotonic()
    r_ax = _run_tool([lake_exe, "env", "lean", "-DElab.async=false", "-DwarningAsError=true", "Audit.lean"], cwd=pkg, env=env)
    w_ax = round(time.monotonic() - t0, 2)
    need(r_ax.returncode == 0, f"Audit.lean failed (rc={r_ax.returncode}): {(r_ax.stdout + r_ax.stderr)[-800:]}")
    got_axioms = va.parse_axioms_output(r_ax.stdout + "\n" + r_ax.stderr)
    want_axioms = receipt["axioms_by_theorem"]
    need(got_axioms == want_axioms, f"Audit.lean axioms differ from receipt ({len(got_axioms)} vs {len(want_axioms)})")
    need(all(set(v) <= va.STANDARD_AXIOMS for v in got_axioms.values()), "nonstandard axiom detected in Audit.lean")

    # 3. lake env leanchecker -v --fresh Audit
    t0 = time.monotonic()
    r_fresh = _run_tool([lake_exe, "env", "leanchecker", "-v", "--fresh", "Audit"], cwd=pkg, env=env)
    w_fresh = round(time.monotonic() - t0, 2)
    comb_fresh = r_fresh.stdout + r_fresh.stderr
    need(r_fresh.returncode == 0, f"leanchecker --fresh Audit failed (rc={r_fresh.returncode}):\n{comb_fresh[-1200:]}")
    need("replaying Audit with --fresh" in comb_fresh, f"missing --fresh replay banner: {comb_fresh[-300:]}")

    # 4. Planted-False (debug.skipKernelTC) & corrupted Port.olean refusal probes
    lib_dir = pkg / ".lake/build/lib/lean"
    t0 = time.monotonic()
    planted_src = pkg / "Planted.lean"
    planted_ol = lib_dir / "Planted.olean"
    planted_src.write_text(PLANTED_FALSE_SRC, encoding="utf-8")
    r_pc = _run_tool([lake_exe, "env", "lean", "-o", str(planted_ol), "Planted.lean"], cwd=pkg, env=env)
    need(r_pc.returncode == 0, f"failed to build planted-False probe: {(r_pc.stdout + r_pc.stderr)[-600:]}")
    r_pl = _run_tool([lake_exe, "env", "leanchecker", "-v", "Planted"], cwd=pkg, env=env)
    planted_src.unlink(missing_ok=True)
    planted_ol.unlink(missing_ok=True)
    need(r_pl.returncode != 0 and "planted_false" in (r_pl.stdout + r_pl.stderr),
         f"leanchecker accepted planted_false: {(r_pl.stdout + r_pl.stderr)[-500:]}")

    port_ol = lib_dir / "Port.olean"
    need(port_ol.is_file(), "missing built Port.olean")
    orig_ol = port_ol.read_bytes()
    try:
        port_ol.write_bytes(b"\x00" * 64 + orig_ol[64:])
        r_cor = _run_tool([lake_exe, "env", "leanchecker", "-v", "--fresh", "Audit"], cwd=pkg, env=env)
    finally:
        port_ol.write_bytes(orig_ol)
    need(r_cor.returncode != 0, "leanchecker accepted corrupted Port.olean header")
    w_probes = round(time.monotonic() - t0, 2)

    # 5. All 27/27 localized theorem mutations from lean_mutants.json
    t0 = time.monotonic()
    port_lines = (pkg / "Port.lean").read_text(encoding="utf-8").splitlines()
    probes_out = ["import Port", "open Port"]
    spans: list[tuple[str, int, int, int]] = []
    for m in mut_doc["mutants"]:
        ln_no = m["line"]
        a = m["theorem_start_line"] - 1
        b = m["theorem_end_line"]
        part = list(port_lines[a:b])
        rel_idx = ln_no - 1 - a
        need(m["old"] in part[rel_idx], f"mutant {m['id']} old anchor missing at Port.lean:{ln_no}")
        part[rel_idx] = part[rel_idx].replace(m["old"], m["new"], 1)
        probes_out.append(f"namespace Mut_{m['id']}")
        span_start = len(probes_out) + 1
        probes_out.extend(part)
        span_end = len(probes_out)
        probes_out.append(f"end Mut_{m['id']}")
        spans.append((m["id"], ln_no, span_start, span_end))

    probes_file = pkg / "Probes.lean"
    probes_file.write_text("\n".join(probes_out) + "\n", encoding="utf-8")
    r_mut = _run_tool([lake_exe, "env", "lean", "-DElab.async=false", "Probes.lean"], cwd=pkg, env=env)
    w_mut = round(time.monotonic() - t0, 2)
    mut_log = r_mut.stdout + "\n" + r_mut.stderr
    errs = [(int(i), msg) for i, msg in re.findall(r"Probes\.lean:(\d+):\d+: error(.*)", mut_log)]
    need(r_mut.returncode == 1 and bool(errs), f"Probes.lean did not fail as expected (rc={r_mut.returncode}):\n{mut_log[-1000:]}")
    for mid, ln_no, s_lo, s_hi in spans:
        local = [(i, msg) for i, msg in errs if s_lo <= i <= s_hi and not NON_SEMANTIC_ERR_RE.search(msg)]
        need(bool(local), f"mutant {mid} (Port.lean:{ln_no}) was not rejected inside span [{s_lo}, {s_hi}]:\n{mut_log[-1500:]}")

    got_init = _init_sha256(Path(tc["prefix"]))
    return {
        "lean_version": tc["version"],
        "init_sha256_matched": got_init == va.INIT_SHA256,
        "build_wall_s": w_build,
        "axioms_wall_s": w_ax,
        "axioms_matched": len(got_axioms),
        "leanchecker_fresh_wall_s": w_fresh,
        "probes_wall_s": w_probes,
        "planted_false_refused": True,
        "corrupted_olean_refused": True,
        "mutants_wall_s": w_mut,
        "mutants_refused": len(spans),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--with-lean", action="store_true", help="build lean/, check axioms, run leanchecker --fresh Audit, refusal probes, and 27/27 mutants")
    ap.add_argument("--toolchain", metavar="DIR", help="explicit Lean 4.37.0 dir or dir/bin (supports ~ expansion; implies --with-lean)")
    ap.add_argument("--threads", type=int, default=2, help="LEAN_NUM_THREADS for Lean builds (default %(default)s)")
    ap.add_argument("--out", metavar="FILE", type=Path, help="optional JSON report destination")
    args = ap.parse_args()

    t0 = time.monotonic()
    with_lean = bool(args.with_lean or args.toolchain is not None)

    try:
        # Upfront fail-closed Lean toolchain check BEFORE verify_all (< 0.5 s exit 2 on bad --toolchain)
        tc_info: dict[str, str] | None = None
        if with_lean:
            tc_info = validate_toolchain_upfront(args.toolchain, args.threads)

        va_summary, va_lines = va.run_all()
        print(f"PASS verify_all ({va_summary['isa']}, {va_summary['wall_s']:.2f} s)", flush=True)
        for ln in va_lines:
            print("  " + ln, flush=True)

        lean_res: dict | None = None
        if with_lean and tc_info is not None:
            tmp = Path(tempfile.mkdtemp(prefix="deltanet-port-lean-"))
            try:
                lean_res = verify_lean_live(tc_info, tmp, args.threads)
            finally:
                _clean_rmtree(tmp)
            print(
                f"PASS Lean 4.37.0 live replay: build={lean_res['build_wall_s']:.2f}s, "
                f"axioms={lean_res['axioms_matched']}/27, "
                f"leanchecker --fresh Audit={lean_res['leanchecker_fresh_wall_s']:.2f}s, "
                f"planted-False & corrupted-Port.olean refused ({lean_res['probes_wall_s']:.2f}s), "
                f"mutants={lean_res['mutants_refused']}/27 ({lean_res['mutants_wall_s']:.2f}s)",
                flush=True,
            )
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    except Missing as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    wall = round(time.monotonic() - t0, 2)
    report = {
        "verdict": "PASS",
        "exit_code": 0,
        "isa": platform.machine(),
        "wall_s": wall,
        "verify_all": va_summary,
        "lean": lean_res,
    }
    if args.out is not None:
        args.out.write_text(json.dumps(report, indent=2, sort_keys=False) + "\n", encoding="utf-8")

    print(f"PASS verify ({report['isa']}, {wall:.2f} s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
