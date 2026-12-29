# Attribution

Code, formal proofs, verification runners, and documentation in this package:
Copyright (c) 2026 Keven Crick, licensed under the Apache License, Version 2.0 (see `LICENSE`).

## Referenced Public Model Architecture (Weights Not Included)

- **Qwen/Qwen4-35B-A3B** (Qwen Team, Apache License 2.0, Hugging Face revision
  `c93e56b88723044caa5fb44d752795e41f7a0cc8`, `model_type = qwen4_moe_text`):
  40 layers (`30` Gated DeltaNet `linear_attention` layers, `10` full attention layers),
  `hidden_size = 2048`, `linear_num_key_heads = 16`, `linear_num_value_heads = 32`,
  `linear_key_head_dim = 128`, `linear_value_head_dim = 128`, `linear_conv_kernel_dim = 4`,
  `vocab_size = 248320`, `dtype = bfloat16`, `rms_norm_eps = 1e-6`.
  No model weights are bundled in this package; only public architectural dimensions from
  `config.json` are used in capacity accounting (`cross.cpp`, `accounting.log`, `verify_all.py`).

## Archived Historical Single-Host Receipts (`evidence/`)

- Files in `evidence/` (`ulp.json`, `chunk.json`, `kill.json`, `cpu.json`, `burst.log`) are
  archived historical single-host outputs produced with PyTorch (`2.15.0+cu132`, BSD-3-Clause)
  and Hugging Face `transformers` (`5.26.0`, Apache License 2.0) reference Gated DeltaNet
  implementations (`fla = false`, `tf32 = false`), plus a standalone native C++ replay (`cpu.json`).
  They are included for full provenance and cross-checking of reported numbers, and are
  explicitly NOT re-executed by `verify_all.py` or `verify.py`.

## Prior Systems and Formal Foundations Credited

- **Gated DeltaNet and Delta Rule:** Yang, Kautz, and Hatamizadeh (*Gated Delta Networks*,
  arXiv:2412.06464v3); Yang et al. (*Parallelizing Linear Transformers with the Delta Rule*,
  arXiv:2406.06484v6); Schlag, Irie, and Schmidhuber (*Linear Transformers Are Secretly Fast
  Weight Programmers*, arXiv:2102.11174v3); Katharopoulos et al. (arXiv:2006.16236v3).
- **In-Model Recurrent Memory Systems:** `divagr18/QwenFX` (commit `6da5a858`, read-only ~124-byte
  row + blank ballast partner geometry at ~4.16 B/B and 128 B/B autonomous writable RAM);
  `fermionresearch/qwenlinux` (commit `1d2b7572`, 64 B/B differential FP32 writable RAM in an
  autonomous RV32IMA CPU); `ChetasLua/qwen4-computer` (commit `5fc3b938`, 128 B/B writable RAM on
  Qwen4-35B-A3B); `divagr18/qwenputer`; `vixhal-baraiya/qwenGPU`; `dylanler/neural-ram-deltanet-cliffs`
  (commit `a045924e`, QR-orthonormal addressing).
- **Floating-Point Arithmetic and Machine-Checked Verification:** IEEE Std 754-2019; Higham (2002);
  Goldberg (1991); Muller et al. (2018); Lean 4 (de Moura and Ullrich, CADE 28, Apache License 2.0).
  See the companion manuscript and its 54-entry bibliography for the complete related-work comparison.
