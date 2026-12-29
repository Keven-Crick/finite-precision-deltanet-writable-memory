# Finite-Precision Writable Memory in Gated DeltaNet Transformers

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
**Version:** 1.0.0 (December 29, 2026) | **License:** Apache-2.0
**Version DOI:** [10.5281/zenodo.25761356](https://doi.org/10.5281/zenodo.25761356) | **Concept DOI:** [10.5281/zenodo.25761355](https://doi.org/10.5281/zenodo.25761355)
**Repository:** [https://github.com/Keven-Crick/finite-precision-deltanet-writable-memory](https://github.com/Keven-Crick/finite-precision-deltanet-writable-memory)

This repository contains the manuscript (`latex/main.tex`, `latex/references.bib`, `latex/main.pdf`, 20 pages, 54 live-verified references in exact 1:1 BibTeX parity, 3 inline vector TikZ figures, zero embedded rasters) and self-contained offline verification artifact (`repro/`: 21 manifest-listed files plus `repro/SHA256SUMS`; zero pretrained model weights and zero GitHub Actions CI workflows) studying a host-controlled writable byte memory port in the Gated DeltaNet linear-attention layers of `Qwen/Qwen4-35B-A3B` (Hugging Face revision `c93e56b88723044caa5fb44d752795e41f7a0cc8`, Apache-2.0).

## Contribution Categories and Search-Boundary Disclosure

- **Contribution Badges:** **Formalization** | **Rediscovery + Extension** | **Independent Verification**. **Original Discovery is not claimed for any result**, and no global novelty or priority claim is made. Literature searches conducted on December 29, 2026 UTC covered arXiv, Zenodo, DataCite, Crossref, OpenAlex, GitHub, and Hugging Face, and did not exhaustively search paywalled venues, patents, institutional technical reports, or private repositories.
- **Compounding Leverage:** The directional local-binade cell pattern (`step`, `window`, `cell`, `bfAligned`, `readOut` in `repro/lean/Port.lean`) transfers directly to certifying any fixed-scale low-precision readout above an FP32 accumulator whose query and accumulation error remains strictly within half a ULP of the nearest shifted output grid point. Separating raw pre-integer BF16 readback, integer-rounded byte decoding, final FP32 state, and complete session allocation provides a reusable audit checklist against silent contraction-residual bugs in recurrent state ports.

## Summary of Verified Results

### 1. Head Geometry and Unshifted-Zero Contraction Residuals

- **Head layout (crediting `QwenFX`):** Each `128 x 128` FP32 Gated DeltaNet head matrix (`65,536 B`) carries `127` writable payload rows (`0..126`) x `124` writable payload columns (`0..123`) = `15,748 B` (`4.161544323 B/B` raw recurrent layout, `15,118,080 B` across `30 x 32 = 960` heads), `2` ballast columns (`124..125`) holding `1024` on each writable row `0..126` (preserved bit-exactly under `beta = 2^-33` since `1024 * 2^-33 = 2^-23 < 2^-15 = ulp^-(1024)/2`, yielding `ballast = BF16(1024 * q) = 64` and exact `rms = 8.0`), `2` reserved zero columns (`126..127`), and `1` blank paired query row (`Row 127`) maintained strictly at `0` across all `128` columns as the 2-hot L2 query partner enforcing `q = u / 16` (`u = 1 - 2^-23`). This extends `QwenFX`'s read-only ~124-byte row-plus-partner layout to writable storage strictly under host-supplied signed differences `v = (j - i) * 2^-10`.
- **Two exact unshifted-zero failure traces:** Under unrestricted chunked prefill with an unshifted logical zero (`0` stored at floating-point zero), FP32 contraction produces exact nonzero BF16 immediate readouts -- specifically `-2^-23` (`-0x1p-23`) on a fused `255 -> 0` reset and `+2^-16` (`0x1p-16`, `1.52587890625e-05`) on the deterministic `PCG64` (`0x362470`) stream at Row 5, Col 35 (`154 -> 197 -> 0` at store indices `15, 95, 99`) -- even though integer-rounded decoding and the final FP32 state image both report `0` errors.

### 2. Guarded Shifted-Symbol Contract and Anti-Inflation Lean 4.37.0 Accounting

- **Sufficient contract:** Shifting logical bytes `i in {0..255}` to `x = (i + 1) * U` (`U = 2^-43`, eliminating the zero binade on all payload cells) together with a distinct-address `Fin 64` chunk collision guard (flushing and zero-padding on repeat row, length `64`, and end of stream) guarantees exact FP32 final state (`store`) and exact post-BF16 immediate readout (`readOut`) for every ordered transition `(i, j) in {0..255}^2` under any query rounding grids up to `2^-15` byte (error `<= 6e12` ticks inside the minimum `2^47`-tick BF16 half-gap: `23.4562x` margin).
- **Pure-`Init` Lean 4.37.0 proof (`repro/lean/Port.lean`, `repro/lean/Audit.lean`):** `202` lines, `packages = []` (zero Mathlib, zero external dependencies), zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `Float`; `19` non-theorem declarations (`17 def`, `1 structure`, `1 abbrev`); pinned Lean `4.37.0` commit `8ace68f13a4e` (`Init` SHA-256 `b169f478e14243e0acc14d96a55f381b4b7627a1ee1d30266666311c75602c5c`).
- **`27` audited public theorems (`Audit.lean` 1:1 parity, standard axioms only: `14` none, `2` `propext`, `11` standard 3 `{propext, Classical.choice, Quot.sound}`):**
  - **`11` (`40.7%`) general scalar rounding and invariant theorems:** `Port.err`, `Port.spacing`, `Port.tiny`, `Port.delta`, `Port.state`, `Port.window`, `Port.cell`, `Port.bfAligned`, `Port.immediate`, `Port.limits`, `Port.allPairs`.
  - **`4` (`14.8%`) one-hot guard and top-level theorems:** `Port.offDiag`, `Port.diag`, `Port.pad`, `Port.guarded`.
  - **`12` (`44.4%`) concrete `by decide` counterexample identities:** `Port.coeff`, `Port.product`, `Port.resetRead`, `Port.separate`, `Port.entry`, `Port.negative`, `Port.chunk`, `Port.secondRead`, `Port.resetScored`, `Port.secondScored`, `Port.endReset`, `Port.endRandom`.
- **Dual-ISA kernel and mutation verification:** Both `.lean` source files are 100% byte-identical to the settled Dual-ISA verification archive (`edited_lean_lines: []`), passing `lake --wfail build`, `27/27` `#print axioms`, `lake env leanchecker -v --fresh Audit`, and `27/27` localized theorem mutations (`repro/lean_mutants.json`) with identical architecture-normalized check digests (`f099f6a128b57438...`) on `x86_64` (`68.761 s` whole archived replay wall time, `613.5 MiB` / `628,216 KiB` peak RSS) and `aarch64` (`95.519 s` whole archived replay wall time, `620.5 MiB` / `635,392 KiB` peak RSS).

### 3. Independent C++20 and Pure-Python Verification

- **C++20 IEEE-754 cross-check (`repro/cross.cpp`):** Compiled with `-O2 -std=c++20 -ffp-contract=off -fno-fast-math -fsanitize=address,undefined` (with automatic sanitizer fallback if unavailable). Verifies both unshifted-zero traces (`-0x1p-23f`, `0x1p-16f`), all **`65,536` ordered byte pairs; two state-grouping checks (`131,072` total) and three query-order checks per pair (`196,608` total using `d = beta*v - beta*x`: `q*x + q*d`, `fma(q, d, q*x)`, `fma(q, x, q*d)`)**, uniform-row RMS ballast (`rms = 8`), and all `8` exact capacity ratios matching `repro/accounting.log` on both CPU ISAs.
- **Pure-Python stdlib checks (`repro/verify_all.py`):** Reproduces NumPy-compatible `SeedSequence(0x362470)` + `PCG64` (`Row 5, Col 35: 154 -> 197 -> 0` at `[15, 95, 99]`; `Fin 64` guard = `7,179` chunks / `459,456` padded positions), enumerates all `65,280` finite BF16 inputs for SiLU (`471/511` direct preimages + `40/40` same-sign two-pulse decompositions), reconciles all receipts, and runs **`26` in-memory single-fault damaged-copy refusals (`F01..F26`)** with zero disk writes inside `repro/`.

### 4. Paired Multi-Denominator Capacity Accounting and Scope Limits

Always report both **`4.162 B/B`** (recurrent raw matrix) and **`9.125 B/B`** (single-session typed total) together with their explicit exclusions:

| Label | Allocation / Denominator | Allocated (B) | Useful (B) | Exact Fraction | Ratio (B/B) |
|---|---|---:|---:|---|---:|
| `matrix` | One head / raw payload | 65,536 | 15,748 | `16384/3937` | `4.161544323` |
| `port` | 30 x 32 heads / raw payload | 62,914,560 | 15,118,080 | `16384/3937` | `4.161544323` |
| `typed` | 30 x 32 heads / typed slots (95.91%) | 62,914,560 | 14,500,352 | `122880/28321` | `4.338829844` |
| `native` | 6 native geometries / raw payload | 377,487,360 | 90,708,480 | `16384/3937` | `4.161544323` |
| `workspace` | 6 native / addressable workspace | 377,487,360 | 88,473,600 | `64/15` | `4.266666667` |
| `records` | 6 native / typed records | 377,487,360 | 87,868,800 | `65536/15255` | `4.296034087` |
| `live` | 6 native / observed live (`cpu.json`*) | 377,487,360 | 80,398,476 | `10485760/2233291` | `4.695205417` |
| **`one-session`** | **State + tied ctrl (67.4 MB) + conv (2.0 MB) / typed** | **132,317,568** | **14,500,352** | **`1033731/113284`** | **`9.125127997`** |

*Transcribed from archived `repro/evidence/cpu.json` (not re-executed). Even `9.125 B/B` is not process RSS: it excludes pretrained model weights (`56.82 B` tensor parameters), the host readback/difference journal, temporary activations, framework overhead, and the optional `800 MB` native trace log. Untied controller weights across 30 layers would scale `30x` to `2,023,107,840 B`.

**Strict scope fences:**
- The port is **non-autonomous** (host supplies signed differences, two-pulse splits, and the `Fin 64` guard); nominal geometry comparisons against autonomous in-model CPUs (`64 B/B` `QwenLinux`, `128 B/B` `qwen4-computer` / `QwenFX` writable) are geometry-only ratios, never matched-functionality memory savings or speedups.
- Files in `repro/evidence/` (`ulp.json`, `chunk.json`, `kill.json`, `cpu.json`, `burst.log`) are **archived historical single-host PyTorch/CUDA (`fla=false`, `tf32=false`) and native C++ receipts** hash-verified for provenance and **not re-executed** by offline verifiers.
- Neither `Port.lean` nor `cross.cpp` certifies fused `flash-linear-attention` Triton kernels, TF32, GPU SASS/PTX instruction schedules, or general text-generation noninterference (isolated inherited text probes cover only 7 positions).

## Quick Start (Offline, Read-Only Safe)

```bash
# 1. Verify root and repro SHA-256 manifests
sha256sum -c --strict SHA256SUMS
(cd repro && sha256sum -c --strict SHA256SUMS)

# 2. Fast offline verification (< 15 s; Python 3.11+ stdlib + C++20 compiler, no Lean needed)
python3 -I -B repro/verify_all.py

# 3. Full offline verification including Lean 4.37.0 build, 27/27 axioms,
#    lake env leanchecker -v --fresh Audit, refusal probes, and 27/27 theorem mutations
python3 -I -B repro/verify.py --with-lean

# 4. Point explicitly to an unpacked Lean 4.37.0 directory (no ambient PATH fallback)
python3 -I -B repro/verify.py --with-lean --toolchain /path/to/lean-4.37.0-linux
```

Both verifiers write nothing inside the repository tree (safe on `0555`/`0444` read-only copies invoked from `/`). Exit codes:
- `0`: all verification checks passed;
- `1`: failed verification checks, including manifest format/integrity failures (malformed or duplicate manifest entries, checksum mismatches, and unhashed extra files);
- `2`: missing required files or tools (C++20 / Lean 4.37.0), an empty manifest, or CLI usage/validation errors in `verify.py`.

## Repository Layout

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf`: camera-ready LaTeX source, 54-entry bibliography, and compiled 20-page PDF.
- `repro/`: self-contained offline verification artifact (`lean/Port.lean`, `lean/Audit.lean`, `cross.cpp`, `accounting.log`, `verify_all.py`, `verify.py`, `lean_mutants.json`, `lean_verification_receipt.json`, `expected_output.json`, `source_edits.json`, `evidence/*`, `README.md`, `ATTRIBUTION.md`, `LICENSE`, `SHA256SUMS`).
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS`: release metadata, Apache-2.0 license, and full root SHA-256 manifest.
