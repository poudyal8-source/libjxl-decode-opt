/-
# Formalization: `Select` & `ClampedGradient` exact algebraic simplifications

Kernels in `lib/jxl/modular/encoding/context_predict.h:407-431`:
1. `Select(a, b, c)`:
     p = a + b - c;
     pa = abs(p - a);
     pb = abs(p - b);
     return pa < pb ? a : b;
   Theorem `select_simplified`:
     For ALL `a, b, c : Int`,
       `Select(a, b, c) = if |b - c| < |a - c| then a else b`.
   Eliminates `p = a + b - c` and two dependent subtractions!

2. `ClampedGradient(n, w, l)`:
     m = min(n, w); M = max(n, w);
     grad = n + w - l;
     grad_clamp_M = (l < m) ? M : grad;
     return (l > M) ? m : grad_clamp_M;
   Theorem `clampedGradient_eq_clamp`:
     For ALL `n, w, l : Int`,
       `ClampedGradient(n, w, l) = max (min n w) (min (max n w) (n + w - l))`.
   And `clampedGradient_symm`: `ClampedGradient(n, w, l) = ClampedGradient(w, n, l)`.
-/

namespace PredictorsSimpleProof

def intAbs (x : Int) : Int := if x < 0 then -x else x

def selectOrig (a b c : Int) : Int :=
  let p := a + b - c
  let pa := intAbs (p - a)
  let pb := intAbs (p - b)
  if pa < pb then a else b

def selectFast (a b c : Int) : Int :=
  if intAbs (b - c) < intAbs (a - c) then a else b

/-- Main theorem 1: `Select(a, b, c)` simplifies directly to `|b - c| < |a - c| ? a : b`. -/
theorem select_simplified (a b c : Int) :
    selectOrig a b c = selectFast a b c := by
  unfold selectOrig selectFast intAbs
  dsimp only
  have h1 : a + b - c - a = b - c := by omega
  have h2 : a + b - c - b = a - c := by omega
  rw [h1, h2]

def clampedGradientOrig (n w l : Int) : Int :=
  let m := min n w
  let M := max n w
  let grad := n + w - l
  let grad_clamp_M := if l < m then M else grad
  if l > M then m else grad_clamp_M

def clampedGradientClamp (n w l : Int) : Int :=
  max (min n w) (min (max n w) (n + w - l))

/-- Main theorem 2: `ClampedGradient` equals `clamp(min(n,w), max(n,w), n + w - l)`. -/
theorem clampedGradient_eq_clamp (n w l : Int) :
    clampedGradientOrig n w l = clampedGradientClamp n w l := by
  unfold clampedGradientOrig clampedGradientClamp
  dsimp only
  omega

/-- Symmetry of `ClampedGradient` in `(n, w)`. -/
theorem clampedGradient_symm (n w l : Int) :
    clampedGradientOrig n w l = clampedGradientOrig w n l := by
  rw [clampedGradient_eq_clamp, clampedGradient_eq_clamp]
  unfold clampedGradientClamp
  omega

end PredictorsSimpleProof
