/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma Slack.impossible (h : Slack (x*y+u*v) (w*v) (y+v))
    (hx : 0 < x) (hu : w < u) (hy : 0 ≤ y) (hv : 0 < v)
    (hx' : 1 ≲ₐ x) (hu' : 1 ≲ₐ u-w) : False := by
  obtain ⟨e,he,hh⟩ := h
  have hp := mul_nonneg hx.le hy
  have hq := mul_pos (sub_pos.mpr hu) hv
  have hb : x*y+(u-w)*v ≤ e := by linarith
  have h₁ := (hx'.mul_right y).trans (below hp ((le_add_of_nonneg_right hq.le).trans hb))
  have h₂ := (hu'.mul_right v).trans (below hq.le ((le_add_of_nonneg_left hp).trans hb))
  rw [one_mul] at h₁ h₂
  exact he.not_ge (add_pos_of_nonneg_of_pos hy hv).ne' (h₁.add h₂)

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i true T)
include h

variable {K : ℝ} {d' : Label m}


lemma cheaper (hk : C.Cheap K) (hK : 0 < K) (hj : (j,false) ∈ P₀.roles)
    (hl : (d',true) ∈ P₀.roles)
    (hj' : -T/scalar tiny K < S.pay (C.vector j))
    (hl' : -T/scalar tiny K < S.pay (C.vector d'))
    (hn : S.Q C ≤ 0 → S.Q C ≲ₐ P₀.G S + T*S.x) : P₀.A i ≤ P₀.A d' := by
  have ht := mul_pos h.pos h.xp
  have hg := P₀.nn h.toBasic
  have hc := scalar_pos (U := tiny) |>.mpr hK
  let a := T/scalar tiny K
  have he : a = scalar tiny K⁻¹ * T := div_eq_inv_mul ..
  have hh : a ≍ₐ T := he ▸ scalar_factor (inv_ne_zero hK.ne') _
  rw [neg_div] at hj' hl'
  have hu := h.test_q hj hj'.le hn (last hg ht.le) (first hg ht.le) (div_pos h.pos hc) hh.2
  have hi : S.Inquiry P₀ i j T a (P₀.G S + T*S.x) :=
    ⟨h,hj,first hg ht.le,last hg ht.le,(hh.1.mul_right _).trans (last hg ht.le),
      div_pos h.pos hc,hu⟩
  have hv := hi.compare hl hl'.le
  have ha : scalar tiny (C.ceiling i d' j)*(a*S.x) =
      scalar tiny (C.ceiling i d' j/K)*(T*S.x) := by
    rw [he,div_eq_mul_inv,show scalar tiny (C.ceiling i d' j * K⁻¹) =
      scalar tiny (C.ceiling i d' j)*scalar tiny K⁻¹ from rfl]
    ring
  rw [ha] at hv
  by_contra! hw
  have hp := sub_pos.mpr hw
  have hb := sub_pos.mpr (hk i d' j (h.valid.speed h.member))
  exact hv.impossible (scalar_pos.mpr hp) (sub_pos.mp (scalar_pos.mpr hb))
    hg ht (scalar_lower hp.ne') (scalar_lower hb.ne')

end Charged
end Spot
end FastSector

end STLC3
