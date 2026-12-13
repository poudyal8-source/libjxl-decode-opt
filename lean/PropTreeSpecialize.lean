/-
# Formalization: `MATreeLookup` used-property invariance (dead property elimination)

Kernel: `MATreeLookup::Lookup` + `detail::Predict` in
`refs/libjxl/lib/jxl/modular/encoding/context_predict.h`.

Models the exact 2-level `FlatDecisionNode` traversal of `MATreeLookup::Lookup`:
- Each non-leaf node reads `props[property0]`, `props[propL]`, `props[propR]`,
  and transitions to `childID + (if p0 then 2 + off1 else off0)`.
- `treeReadsProps nodes` is the predicate that property `i` is read by at least
  one non-leaf node in `nodes`.

Main non-trivial theorem (`lookup_equiv_on_used`):
If two property arrays `p1` and `p2` agree on every property index `i` that is
read by any non-leaf node in the `FlatTree`, then `lookupFuel fuel nodes pos p1`
and `lookupFuel fuel nodes pos p2` return the EXACT same `LookupResult` for all
starting positions `pos` and step budgets `fuel`.

Optimization unlocked:
- Compile-time or channel-specialized property computation: before the row loop
  in `DecodeModularChannelMAANS`, compute the bitmask `used_mask` of properties
  referenced by `tree` (plus property 9 if property 8 is used, since property 8
  reads the previous pixel's property 9).
- Dispatch to a template-specialized inner loop (e.g. for the dominant mask
  `{0, 9, 10, 11, 15}` / `{0, 9, 10, 11, 12, 15}` or a few common masks) that
  computes ONLY the needed properties into a tiny stack array / registers,
  skipping ~8 dead property computations and stores per pixel with ZERO runtime
  branches inside the pixel loop!
-/

namespace PropTreeSpecializeProof

structure LeafResult where
  context : Nat
  predictor : Nat
  offset : Int
  multiplier : Int
deriving DecidableEq, Repr

inductive FlatNode where
  | leaf (res : LeafResult)
  | branch (prop0 : Nat) (split0 : Int)
           (propL : Nat) (splitL : Int)
           (propR : Nat) (splitR : Int)
           (childID : Nat)

/-- Step-bounded `MATreeLookup::Lookup` over a `FlatTree` (`Nat → FlatNode`). -/
def lookupFuel (nodes : Nat → FlatNode) (props : Nat → Int) :
    Nat → Nat → Option LeafResult
  | 0, _ => none
  | fuel + 1, pos =>
    match nodes pos with
    | FlatNode.leaf res => some res
    | FlatNode.branch p0 s0 pL sL pR sR cid =>
      let b0 := decide (props p0 ≤ s0)
      let off0 := if props pL ≤ sL then 1 else 0
      let off1 := 2 + (if props pR ≤ sR then 1 else 0)
      let nextPos := cid + (if b0 then off1 else off0)
      lookupFuel nodes props fuel nextPos

/-- Predicate: property index `k` is read by some non-leaf node in `nodes`. -/
def usedProp (nodes : Nat → FlatNode) (k : Nat) : Prop :=
  ∃ pos p0 s0 pL sL pR sR cid,
    nodes pos = FlatNode.branch p0 s0 pL sL pR sR cid ∧
    (k = p0 ∨ k = pL ∨ k = pR)

/-- Main theorem: `MATreeLookup::Lookup` depends ONLY on properties in
`usedProp nodes`. Any dead property can be omitted/unwritten without changing
the lookup result. -/
theorem lookup_equiv_on_used (nodes : Nat → FlatNode) (p1 p2 : Nat → Int)
    (hagree : ∀ k, usedProp nodes k → p1 k = p2 k)
    (fuel pos : Nat) :
    lookupFuel nodes p1 fuel pos = lookupFuel nodes p2 fuel pos := by
  induction fuel generalizing pos with
  | zero =>
    rfl
  | succ fuel ih =>
    unfold lookupFuel
    cases hnode : nodes pos with
    | leaf res => rfl
    | branch p0 s0 pL sL pR sR cid =>
      have hp0 : p1 p0 = p2 p0 :=
        hagree p0 ⟨pos, p0, s0, pL, sL, pR, sR, cid, hnode, Or.inl rfl⟩
      have hpL : p1 pL = p2 pL :=
        hagree pL ⟨pos, p0, s0, pL, sL, pR, sR, cid, hnode, Or.inr (Or.inl rfl)⟩
      have hpR : p1 pR = p2 pR :=
        hagree pR ⟨pos, p0, s0, pL, sL, pR, sR, cid, hnode, Or.inr (Or.inr rfl)⟩
      simp only [hp0, hpL, hpR]
      exact ih _

end PropTreeSpecializeProof
