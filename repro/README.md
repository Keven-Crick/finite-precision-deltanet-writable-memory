# Finite-Precision Writable Memory in Gated DeltaNet Transformers (v1.0.0)

Copyright (c) 2026 Keven Crick — Apache License, Version 2.0 (`LICENSE`).

Offline verification artifact for the companion paper *Finite-Precision Writable Memory in Gated
DeltaNet Transformers: Contraction Residuals, Guarded Shifted-Symbol Contracts, and Machine-Checked
Verification*.

## Contribution Categories and Scope Disclosure

- **Contribution Badges:** **Formalization** | **Rediscovery + Extension** | **Independent Verification**.
  No global novelty or priority claim is made; the dated 2026-12-29 UTC literature scan covered
  arXiv, Zenodo, DataCite, Crossref, OpenAlex, GitHub, and Hugging Face, and did not exhaustively
  search paywalled journals, patents, technical reports, or unindexed repositories.
- **Compounding Leverage:** The directional local-binade proof pattern (`step`, `window`, `cell`,
  `bfAligned`, `readOut` in `lean/Port.lean`) transfers directly to certifying any fixed-scale
  low-precision readout above an FP32 accumulator whose query and accumulation errors remain
  strictly within half a ULP of the nearest shifted output grid point. The four-metric score split
  (raw pre-integer BF16 readback, integer-rounded byte, final FP32 state image, and full single-session
  storage footprint) provides a reusable audit checklist against silent contraction-residual bugs.

## What This Package Verifies

1. **Pure-`Init` Lean 4.37.0 Proof (`lean/Port.lean`, `lean/Audit.lean`):**
   - `202` lines, zero external dependencies (`packages = []`), zero `sorry`, `admit`, `axiom`,
     `native_decide`, or `unsafe`.
   - **`27` audited public theorems** explicitly decomposed into:
     - **`11` general scalar nearest-even and shifted-symbol invariant theorems** (`err`, `spacing`,
       `tiny`, `delta`, `state`, `window`, `cell`, `bfAligned`, `immediate`, `limits`, `allPairs`);
     - **`4` one-hot guard orthogonality and top-level combined theorems** (`offDiag`, `diag`,
       `pad`, `guarded`);
     - **`12` concrete `by decide` arithmetic counterexample identities** (`coeff`, `product`,
       `resetRead`, `separate`, `entry`, `negative`, `chunk`, `secondRead`, `resetScored`,
       `secondScored`, `endReset`, `endRandom`).
   - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), `lake env leanchecker -v --fresh Audit`
     verified on both `x86_64` and `aarch64`, and all **`27/27` localized theorem mutations**
     (`lean_mutants.json`) rejected strictly inside their respective proof spans.
2. **Independent C++20 Floating-Point Cross-Check (`cross.cpp`):**
   - Compiled with `-O2 -std=c++20 -ffp-contract=off -fno-fast-math -fsanitize=address,undefined`
     (with automatic fallback if sanitizer runtimes are unavailable on an exotic host).
   - Verifies both unshifted zero-reset counterexamples (`-2^-23` = `-0x1p-23` and `+2^-16` = `0x1p-16`,
     both rounding to integer `0`), all **`65,536/65,536`** ordered byte transitions `(i, j)` (two
     state-grouping checks and three query-order checks using `d = beta*v - beta*x` per pair:
     `q*x + q*d`, `fma(q, d, q*x)`, `fma(q, x, q*d)`), RMS ballast normalization, and all **`8` capacity
     accounting ratios** (`4.161544323` recurrent raw through **`9.125127997`** single-session typed
     including `67,436,928 B` tied shared controller and `1,966,080 B` 30-layer conv cache).
3. **Pure-Python Deterministic Re-Checks (`verify_all.py`):**
   - Pure-stdlib NumPy-compatible `SeedSequence` + `PCG64` reproduction of seed `0x362470`
     confirming row `5`, column `35` takes exact values `154 -> 197 -> 0` at store indices
     `[15, 95, 99]` (collision inside chunk `1`) and exact `Fin 64` guard flushing in `7,179` chunks
     (`459,456` padded positions).
   - Exhaustive pure-Python enumeration of all `511` byte increments `d in [-255..255]` confirming
     `471/511` direct BF16 SiLU preimages and `40/40` same-sign two-pulse decompositions.
   - Strict `SHA256SUMS`, `source_edits.json`, static Lean hygiene, and **`26` in-memory
     single-fault damaged-copy refusals** (`F01..F26`).

## Archived Historical Single-Host Receipts (`evidence/`)

The five files under `evidence/` (`ulp.json`, `chunk.json`, `kill.json`, `cpu.json`, `burst.log`)
are **archived historical single-host PyTorch/CUDA (`fla = false`, `tf32 = false`) and native C++
receipts** retained for full numeric provenance. They are **NOT re-executed** by `verify_all.py`
or `verify.py` and are strictly fenced from the Dual-ISA CPU Lean + C++20 verification above.

## Explicit Trust-Boundary and Scope Limits

- **Integer lattice vs. bit-level IEEE-754:** `lean/Port.lean` formalizes nearest-even rounding on
  directional local binade lattices, not bit-level IEEE-754 encodings or exception flags; `cross.cpp`
  exercises real hardware/library IEEE-754 `binary32` FMA and BF16 conversion on all `65,536` pairs.
- **Matrix-to-scalar reduction and induction:** The reduction from a `128 x 128` Gated DeltaNet
  chunk update (unit decay, blank partner row, zero padding) and multi-chunk induction are proved
  on paper in the manuscript; Lean formalizes the one-hot dot isolation and scalar transition theorems.
- **Non-autonomous host-controlled port:** An external host supplies signed differences
  `d = new - old`, two-pulse splits for the `40` non-direct SiLU increments, and the `Fin 64`
  collision guard. This is not an autonomous in-model CPU, does not verify fused `flash-linear-attention`
  Triton kernels or TF32, and credits `QwenFX` for prior ~124-byte + blank-ballast read-only geometry.
- **Storage denominators:** Always report both `4.16154` (raw recurrent matrix) and `9.12513`
  (single-session state + tied controller + conv per typed byte); both exclude pretrained model
  weights, temporary activations, framework overhead, host journal, and optional native trace logs.

## Quick Start (Read-Only Safe from Any Directory)

```bash
# Fast offline verification (< 15 s; Python 3.11+ stdlib + C++20 compiler, no Lean needed)
python3 -I -B verify_all.py

# Full offline verification including Lean 4.37.0 build, #print axioms,
# lake env leanchecker -v --fresh Audit, planted-False / corrupted-olean probes,
# and all 27/27 localized theorem mutations
python3 -I -B verify.py --with-lean

# Point explicitly to an unpacked Lean 4.37.0 directory (or its bin/ subdirectory)
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0-linux

# Verify SHA-256 manifest directly
sha256sum -c --strict SHA256SUMS
```

Nothing is written inside this directory; all temporary builds and sanitizer binaries run in a
private temporary directory removed automatically on exit. Exit codes: `0` = PASS; `1` = failed
verification checks, including manifest format/integrity failures (malformed or duplicate manifest
entries, checksum mismatches, and unhashed extra files); `2` = missing required files or tools
(C++20 / Lean 4.37.0), an empty manifest, or CLI usage/validation errors in `verify.py`.
