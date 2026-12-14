# libjxl-decode-opt

> [!NOTE]
> **Experimental LLM Hill-Climbing Exploration**: This repository is an exploratory experiment in automated LLM-driven optimization (parallel patch-generating subagents, Bayesian sequential benchmarking, adversarial LLM code/proof audits, and Lean 4.36 mathematical-model proofs) targeting [`libjxl`](https://github.com/libjxl/libjxl) commit `00f73b0d59f82622dfe21cc8937e132bc0165cba`. It is **not** an official `libjxl` release, not affiliated with the JPEG XL project, and not intended for production use without independent upstream review and continuous fuzzing.

Bit-exact lossless and lossy decoder optimization patches (`S1`–`S6`), interleaved A/B benchmark data on **x86_64 Xeon** and **Apple Silicon ARM64**, and supporting **Lean 4.36** bounds & equivalence proofs.

## Summary of Results

All patches preserve **100% bit-identical decode output** (SHA256 verified across 6 lossless/lossy test images, `e1/e3/e5/e7/e9` effort sweeps, and `cjxl -e 7 -d 0` encode parity).

### 1. Apple Silicon ARM64 (`S5_ans_local_tight.patch`, frozen interleaved A/B)
Every single metric beats its paired noise floor (`beats_delta = True`, 6/6):

| Metric | Workload | Pristine Base | `S5` Patch | Gain | Round `δ_rel` |
|---|---|---:|---:|---:|---:|
| **M1** | Lossless 1T (`4096²`, `-e 7`) | `2.744s` | **`2.640s`** | **+3.79%** | 2.85% |
| **M2** | Lossless 8T (`4096²`, `-e 7`) | `0.716s` | **`0.511s`** | **+28.73%** | 23.23% |
| **M3** | 4-image sequential 1T | `6.513s` | **`6.264s`** | **+3.82%** | 3.34% |
| **M4** | 4-image concurrent 4P | `2.873s` | **`2.771s`** | **+3.56%** | 3.08% |
| **M5a** | Lossy 1T (`4096²`) | `0.391s` | **`0.355s`** | **+9.22%** | 6.68% |
| **M5b** | Lossy 8T (`4096²`) | `0.104s` | **`0.095s`** | **+8.76%** | 6.16% |

### 2. x86_64 Xeon 4-vCPU Progressive Ablation (`S1` → `S4`, locked `δ_M1 = 0.41%`)
Measured on Intel Xeon @ 2.20 GHz (4 vCPUs, AVX2, Ninja Release, interleaved pairs; raw JSON in [`results/kaggle_stack_ablation.json`](results/kaggle_stack_ablation.json)):

| Layer | Added Mechanism | M1 (lossless 1T) | M2 (lossless 8T) | M3 | M4 | M5a (lossy 1T) | M5b (lossy 8T) |
|---|---|---:|---:|---:|---:|---:|---:|
| **`S1`** | `ErrorWeight` LUT + `divlookup19` + u32 CLZ | **+3.08%\*** | **+3.68%\*** | **+2.71%\*** | +2.83% | −0.01% | +0.93% |
| **`S2`** | + `PropTreeSpecialize` (dead-prop elim) | **+5.00%\*** | **+4.96%\*** | **+5.07%\*** | +4.47% | +0.96% | +1.82% |
| **`S3`** | + `BitReader::LocalState` (local regs) | **+7.79%\*** | **+7.38%\*** | **+7.58%\*** | **+7.79%\*** | +0.05% | +5.56% |
| **`S4`** | + `kZDC2D` + `u_coeff != 0` zero-skip | **+7.95%\*** | **+8.31%\*** | **+7.38%\*** | **+8.03%\*** | −2.94% | +6.38% |

*(\* = exceeds round paired `δ`)*

> **Honest cross-architecture note**: On Broadwell Xeon 1T, `S4`'s `if (u_coeff != 0)` zero-skip branch in `DecodeACVarBlock` dipped M5a by `−2.94%` (branch mispredictions), whereas on Apple Silicon it gained `+8.94%` / `+9.22%` and on Xeon 8T M5b gained `+6.38%`. **`S3_plus_bitreader.patch`** is completely regression-free across both x86_64 and ARM64.

### 2b. x86_64 Xeon 4-vCPU Direct `S6` vs Pristine Upstream + Standard Corpus (`S6_full_stack.patch`)
Measured on Intel Xeon @ 2.20 GHz (4 vCPUs, AVX2, Ninja Release, interleaved pairs; raw JSON in [`results/kaggle_std_corpus_s6.json`](results/kaggle_std_corpus_s6.json) and `S6 vs S5` in [`results/kaggle_s6_vs_s5.json`](results/kaggle_s6_vs_s5.json)):

- **Official [`libjxl/conformance`](https://github.com/libjxl/conformance) suite**: **40 / 40 bit-exact SHA256 PASS** (0 failures).
- **Kodak 24-Image Standard Corpus** (`24 × 768×512`, 96/96 SHA256 PASS) & **1080p Screen-Content / UI / RGBA Alpha** (4/4 SHA256 PASS):

| Corpus / Mode | Pristine Base | `S6` Patch | Gain (1T) | Beats `δ`? |
|---|---:|---:|---:|:---:|
| **Kodak 24 — Lossless (`-e 7 -d 0`)** | `1.84 MP/s` | **`2.21 MP/s`** | **+16.67%\*** | Yes |
| **Kodak 24 — Lossless (`-e 9 -d 0`)** | `1.84 MP/s` | **`2.09 MP/s`** | **+11.80%\*** | Yes |
| **Kodak 24 — Fast-lossless (`-e 1 -d 0`)** | `6.07 MP/s` | `6.07 MP/s` | −0.05% | Neutral |
| **Kodak 24 — Lossy (`-e 7 -d 1.0`)** | `12.11 MP/s` | `12.10 MP/s` | −0.05% *(+0.22% 4T)* | Neutral |
| **Screen-Content / UI / Alpha (`-e 7 -d 0`)** | `6.84 MP/s` | **`7.81 MP/s`** | **+12.42%\*** | Yes |

- **Direct `S6` vs Pristine Upstream `00f73b0d` (4K Suite, 6/6 beat `δ`)**:

| Metric | Workload | Pristine Base | `S6` Patch | Gain vs Pristine | Gain vs `S5` |
|---|---|---:|---:|---:|---:|
| **M1** | Lossless 1T (`4096²`, `-e 7`) | `7.192s` | **`5.686s`** | **+20.94%\*** | **+8.93%\*** |
| **M2** | Lossless 8T (`4096²`, `-e 7`) | `2.935s` | **`2.382s`** | **+18.83%\*** | **+7.85%\*** |
| **M3** | 4-image sequential 1T | `17.479s` | **`14.115s`** | **+19.24%\*** | **+8.87%\*** |
| **M4** | 4-image concurrent 4P | `8.349s` | **`6.640s`** | **+20.47%\*** | **+9.88%\*** |
| **M5a** | Lossy 1T (`4096²`) | `0.918s` | **`0.868s`** | **+5.45%\*** | −0.01% |
| **M5b** | Lossy 8T (`4096²`) | `0.473s` | **`0.421s`** | **+10.95%\*** | +0.09% |

### 3. Effort-Level Sweep (`e1 / e3 / e5 / e7 / e9`, Apple Silicon, 1T, 10/10 SHA256 OK)
Raw JSON in [`results/mac_effort_sweep.json`](results/mac_effort_sweep.json):

| Mode | `e1` | `e3` | `e5` | `e7` | `e9` |
|---|---:|---:|---:|---:|---:|
| **Lossless (`-d 0`)** | −3.37% *(fast-lossless)* | **+12.36%** | **+3.32%** | **+2.74%** | **+2.57%** |
| **Lossy (`-d 1.0`)** | **+6.03%** | **+8.11%** | **+10.51%** | **+11.11%** | **+9.83%** |

## What's Inside Each Patch Layer

1. **`S1_wavg_p0.patch`** (`context_predict.h`):
   - Precomputes `err_weight_fast[4][256]` once per `weighted::State` (99.94% hit rate).
   - Replaces `divlookup[64]` in `WeightedAverage` with `static constexpr divlookup19[wsum - 13]` and explicit 32-bit `FloorLog2Nonzero<uint32_t>`.
2. **`S2_plus_proptree.patch`** (`context_predict.h`, `encoding.cc`):
   - Scans the channel MA tree once (`AnalyzeFlatTree`) and dispatches to `PredictTreeWPNEC_Masked<kMask>` over a stack-allocated `StackProperties` array, skipping dead property calculations with zero runtime branches per pixel.
3. **`S3_plus_bitreader.patch`** (`dec_bit_reader.h`, `dec_ans.h`, `encoding.cc`, `dec_group.cc`):
   - Keeps `BitReader` hot fields (`buf_`, `bits_in_buf_`, `next_byte_`) in local registers across modular row loops and AC block loops (`RefillLocal` delegates to `BoundsCheckedRefill()` near buffer end so `overread_bytes_` semantics are preserved).
4. **`S4_full_stack.patch`** (`ac_context.h`, `dec_group.cc`):
   - Precomputes `constexpr kZDC2D[64][64]`, hoists `context_map` + `nz_ctx` row pointer for 8×8 DCT blocks, and skips sign-unpack/RMW when `u_coeff == 0`.
5. **`S5_ans_local_tight.patch`**:
   - Adds `ANSSymbolReader::ANSLocalState` (keeps `state_` and table pointers in registers), tight `kMaskTight` + `kWpOnly`/`all_mult_one` leaf specialization, 2× unrolled tree walk, and adversarial audit hardening.
6. **`S6_full_stack.patch`** (latest hardened patch, ASan/UBSan + malformed-bitstream verified):
   - **WP interior template & row-pointer hoisting** (`context_predict.h`, `encoding.cc`): stack-local `RowPointers` hoisted once per row in `2 ≤ x < w - 2` (`JXL_DASSERT(y > 1)`), eliminating per-pixel edge checks and `std::vector` indirections.
   - **WP default-coefficient specialization** (`context_predict.h`): checks actual `p1C..p3Ce` values (`16,10,7,7,7,0,0`), skips dead `AddBits(NW/NN)` and `toptop`/`topleft` loads, simplifies multiplies.
   - **32-bit `AliasTable::Lookup32` + split prefetch** (`ans_common.h`, `dec_ans.h`, `encoding.cc`, `dec_group.cc`): 32-bit ANS state update (equal mod 2³²) with `kPrefetch=false` in modular and `kPrefetch=true` in VarDCT AC.
   - **Uniform `HybridUintConfig` in registers** (`dec_ans.h`, `dec_ans.cc`): caches shared `(4,2,0)` / `(4,1,0)` / `lsb=0` configs in `ANSLocalState`.
   - **`ANSLocalState` on Gradient/NoWP tracks + branchless int64 `ClampedGradient`** (`encoding.cc`, `context_predict.h`).
   - **Large-block grouped `kZDC2D` + `nzeros == 0` early return** (`ac_context.h`, `dec_group.cc`): single-store `row_nzeros` for 8×8, fast exit for DC-only blocks, grouped `kZDC2D` row reuse for `log2_covered_blocks > 0`.

## Lean 4.36 Proofs (`lean/`)

See [`lean/README.md`](lean/README.md) for an honest breakdown of which theorems are non-trivial bounds/equivalence proofs (`S6Stack.lean`, `LargeBlockZDC.lean`, `WeightedAverage.lean`, `ZeroDensityContext.lean`, `ErrorWeight.lean`) vs. lightweight/auxiliary lemmas — zero `sorry`, zero `admit`, verified under Lean 4.36.0.

## Reproducing Locally

```bash
./scripts/reproduce.sh patches/S6_full_stack.patch /path/to/your_image.png
```

This clones `libjxl@00f73b0d`, builds pristine `base` and patched `patch` side by side, encodes lossless (`-e 7 -d 0`) and lossy (`-e 7 -d 1.0`), verifies bit-identical SHA256 decode output, and runs interleaved A/B timings.
