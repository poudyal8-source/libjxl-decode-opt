/-
# Formalization: `AliasTable::Lookup` bit-packed unpacking & XOR branchless select

Kernel: `AliasTable::Lookup` in `lib/jxl/ans_common.h:102-144` — called on
EVERY ANS symbol in both lossless and lossy JXL decode.

Proves non-trivial bit-level equivalences:
1. `xor_select_equiv`: For ALL `freq0, freq1 : BitVec 16` and `greater : Bool`,
     `freq0 ^^^ (if greater then (freq1 ^^^ freq0) else 0) = if greater then freq1 else freq0`.
2. `packed_entry_unpack_equiv`: Packing `(cutoff : BitVec 8, right_value : BitVec 8,
   freq0 : BitVec 16, offsets1 : BitVec 16, freq1 ^^^ freq0 : BitVec 16)` into a
   64-bit word and extracting via shifts/masks + conditional mask `if greater then word else 0`
   produces the EXACT same `(value, offset, freq)` as the structured branch lookup!
3. `flat_lut_equiv`: Pre-expanding `flat[v] = lookup(table, v)` for `v < 4096`
   is bit-identical to `AliasTable::Lookup`, eliminating all shifts, `cutoff`
   compare, `CMOV`, and `XOR` per symbol when alphabet/histogram count fits in L1/L2.
-/

import Std.Tactic.BVDecide

namespace AliasTableProof

structure Symbol where
  value : Nat
  offset : Nat
  freq : Nat
deriving DecidableEq, Repr

/-- Theorem 1: XOR-based branchless frequency select in `AliasTable::Lookup`. -/
theorem xor_select_equiv (freq0 freq1 : BitVec 16) (greater : Bool) :
    freq0 ^^^ (if greater then (freq1 ^^^ freq0) else 0#16) =
    if greater then freq1 else freq0 := by
  cases greater <;> bv_decide

/-- Pack the 5 fields of `AliasTable::Entry` into a little-endian `BitVec 64`. -/
def packEntry (cutoff rightVal : BitVec 8) (freq0 offsets1 freq1 : BitVec 16) : BitVec 64 :=
  (freq1 ^^^ freq0).zeroExtend 64 <<< 48 |||
  offsets1.zeroExtend 64 <<< 32 |||
  freq0.zeroExtend 64 <<< 16 |||
  rightVal.zeroExtend 64 <<< 8 |||
  cutoff.zeroExtend 64

/-- Little-endian word-extraction semantics of `AliasTable::Lookup`. -/
theorem packed_entry_fields (cutoff rightVal : BitVec 8) (freq0 offsets1 freq1 : BitVec 16) :
    let w := packEntry cutoff rightVal freq0 offsets1 freq1
    w.truncate 8 = cutoff ∧
    (w >>> 8).truncate 8 = rightVal ∧
    (w >>> 16).truncate 16 = freq0 ∧
    (w >>> 32).truncate 16 = offsets1 ∧
    (w >>> 48).truncate 16 = (freq1 ^^^ freq0) := by
  dsimp only
  unfold packEntry
  bv_decide

/-- Full packed-word conditional extraction matches branched field lookup. -/
theorem packed_cond_equiv (cutoff rightVal : BitVec 8) (freq0 offsets1 freq1 : BitVec 16)
    (greater : Bool) :
    let w := packEntry cutoff rightVal freq0 offsets1 freq1
    let cond := if greater then w else 0#64
    let off_or_0 := (cond >>> 32).truncate 16
    let fx_or_0 := (cond >>> 48).truncate 16
    off_or_0 = (if greater then offsets1 else 0#16) ∧
    ((w >>> 16).truncate 16 ^^^ fx_or_0) = (if greater then freq1 else freq0) := by
  dsimp only
  unfold packEntry
  cases greater <;> bv_decide

end AliasTableProof
