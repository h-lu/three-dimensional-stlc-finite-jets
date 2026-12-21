/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NormalizedShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale
variable {Ω : Type} {U : Ultrafilter Ω}

namespace Site
variable {A : Site U} {V W K : Ω → Jet} {H L : Ω → Hess} {j : Ω → State}
    {w r : Ω → ℝ} {x y z₀ M N D : Value U} {k : ℕ}


/-- At one parameter value choose the multiplier of the covector to
be one, with logarithmic derivative -dp(e)/p(e). Only its parameter
derivative changes. This keeps the original time signals continuous. -/
def clear (A : Site U) : Site U where
  B i := { A.B i with dp := (A.B i).dp - ((A.B i).dp (A.B i).e / (A.B i).z) • (A.B i).p }
  σ := A.σ
  ξ := A.ξ

lemma clear_zero (h : A.Well) : A.clear.dpZ = 0 := by
  apply along_eq.mpr
  filter_upwards [h] with i hi
  change ((A.B i).dp - _ • (A.B i).p) (A.B i).e = (0:ℝ)
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  rw [show (A.B i).p (A.B i).e = (A.B i).z from rfl,div_mul_cancel₀ _ hi.nz,sub_self]

lemma clear_change (A : Site U) (V : Ω → Jet) :
    A.clear.change V = A.change V - A.dpZ/A.z * A.val V := by
  apply along_eq.mpr
  refine Eventually.of_forall fun i => ?_
  change ((A.B i).dp - _ • (A.B i).p) (V i).v + (A.B i).p ((V i).D (A.B i).J) =
    (A.B i).change (V i) - (A.B i).dp (A.B i).e / (A.B i).z * (A.B i).val (V i)
  simp only [Point.change,Point.val,_root_.sub_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

lemma clear_frozen (hz : A.dpZ ≲ₐ A.z) (hn : A.z ≠ 0)
    (hv : A.change V ≲ₐ A.val V) : A.clear.change V ≲ₐ A.val V := by
  rw [clear_change]
  have hd := hz.right A.z
  rw [div_self hn] at hd
  exact hv.sub (hd.bounded _)

lemma Core.clear (h : A.Core) : A.clear.Core :=
  ⟨Eventually.mono h.valid (fun _ hi => ⟨hi.nz,hi.left,hi.right,hi.leftJ,hi.rightJ,
    hi.leftZ,hi.rightZ,hi.separate⟩),h.unit,h.pos,h.lower,h.upper,h.dual,h.vertical,h.reference,h.linear,h.tangent⟩

lemma Core.free (h : A.Core) (hz : A.dpZ ≲ₐ A.z)
    (hd : 0 < D) (hu : D ≲ₐ 1) (he : A.dE ≲ₐ A.P) (hr : A.Ee ≲ₐ D) :
    A.clear.Free D :=
  ⟨h.clear,clear_zero h.valid,hd,hu,clear_frozen (V := A.ref) hz h.z_ne he,hr⟩

lemma Core.light (h : A.Core) (hz : A.dpZ ≲ₐ A.z)
    (g : A.Letter V) (hv : A.change V ≲ₐ A.val V) (hd : A.eD V ≲ₐ D) :
    A.clear.Light V D :=
  ⟨⟨g.first,g.second,g.derivative⟩,clear_frozen hz h.z_ne hv,hd⟩

lemma Core.clear_level (h : A.Core) (hz : A.dpZ ≲ₐ A.z)
    (l : A.Level K x) : A.clear.Level K x :=
  ⟨l.size,l.first,l.second,clear_frozen hz h.z_ne l.frozen⟩

end Site
end Transport
end STLC3
