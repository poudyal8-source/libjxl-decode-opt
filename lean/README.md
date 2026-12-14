# Lean 4.36 Proofs

All `.lean` files in this directory compile cleanly under **Lean 4.36.0** with zero `sorry` and zero `admit`:

```bash
for f in *.lean; do lean "$f" || exit 1; done
```

## Honest Audit Summary (Zero Overselling)

Lean proves properties of the **mathematical integer models**, not C++ compiler/memory safety (which requires conformance tests + ASan/UBSan/fuzzing). Following an independent adversarial audit:

### Non-trivial bounds & equivalence proofs directly backing active patches
- **`S6Stack.lean`**:
  - `stack_S6_composition` (12-conjunct composed theorem) & `lookup32_equiv`: proves unconditional mod-2³² 32-bit ANS state transition (`ansStep32_mod_eq`), `Lookup32` bit-unpacking without `bv_decide` (pure BitVec extensionality), non-tautological `oldClampedGrad = clampedGrad` equivalence, default-header WP predictions, interior pointer disjointness/bounds (`cur_prev_disjoint`), and uniform/lsb0 `HybridUintConfig` equivalence. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **`LargeBlockZDC.lean`**:
  - Proves `log2_covered_blocks ≤ 4` scaled `kZDC2D` bounds/equivalence (`nz' < 64`, `k' < 64`), grouped-index equivalence, single-store `row_nzeros` for `L = 0`, and `nzeros = 0` early-exit equivalence. Standard axioms only.
- **`WeightedAverage.lean`**:
  - `renormSum_bounds`: proves `13 ≤ renormSum w0 w1 w2 w3 ≤ 31` for any 4 weights summing to `≥ 16` (justifies `divlookup19[wsum - 13]`).
  - `weight_sum_ge_16` & `weight_sum_lt_2_30`: proves `16 ≤ weight_sum < 2^30` for any 4 `ErrorWeight` values with `mw < 16` (justifies 32-bit `FloorLog2Nonzero<uint32_t>` and no `uint32_t` wrap).
  - `divlookup19_correct`: verifies all 19 C++ literals in `divlookup19[0..18]` equal `(1 << 24) / (i + 13)` (`by decide`).
- **`ZeroDensityContext.lean`**:
  - `zdc_lt_limit`: proves `ZeroDensityContext(nz, k, 1, 0, prev) < 474` (`kZeroDensityContextLimit`) for all `1 ≤ nz < 64`, `1 ≤ k < 64`, `prev < 2` over the exact C++ tables (matching `dec_frame.cc` padding).
- **`ErrorWeight.lean`**:
  - `cppDivlookup_correct`, `err_index_lt`, `err_no_wrap`: proves the upstream `ErrorWeight` table indices are `< 64` and `mw * divlookup[j] < 2^32`. *(Note: `fast_eq_orig` in this file is tautological by definition and is not cited as a proof of the C++ LUT.)*

### Lightweight / auxiliary / explored-and-refuted basin proofs
- **`PropTreeSpecialize.lean`**: `lookup_equiv_on_used` (congruence lemma for dead-property elimination).
- **`BitReaderRefill.lean`**: `refill_guarantees_56`, `single_refill_covers_ans_and_hybrid` (bit-count bounds `56 ≤ bits_in_buf' ≤ 63` covering 16 + 32 bits).
- **`DecodeACVarBlock.lean`**: `pack_unpack` / `unpack_pack` bijection over `Nat ↔ Int`.
- **`ErrorRing.lean`**, **`SignClamp.lean`**, **`PredictorsSimple.lean`**, **`HybridUintANS.lean`**, **`AliasTable.lean`**: proofs for explored basins that were later refuted on wall-clock speed or not included in `S5`. *(Note: `AliasTable.lean` uses `bv_decide`, which depends on Lean's native SAT evaluator axioms.)*
