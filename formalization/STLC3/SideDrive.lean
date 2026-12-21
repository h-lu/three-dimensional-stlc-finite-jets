/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i false M T)
include L


lemma normalized_speed (hu : u ∈ Icc (0:ℝ) 1) :
    D.logSpeed C i u ∼ₐ -C.sign*(D.time/C.l₀ i (D.spot u)) := by
  have h := L.charged _ hu
  have h₁ : C.l₀ i (D.spot u) ≠ 0 := h.positive.ne'
  have h₂ := h.yp.ne'
  have he := (h.l_speed (L.height_small hu)).mul_right (D.time/
    (C.l₀ i (D.spot u)*(D.spot u).y))
  unfold logSpeed
  convert he using 1 <;> field_simp

lemma log_bound (hu : u ∈ Ioo (0:ℝ) 1) : D.logSpeed C i u ≲ₐ 1 := by
  have hw := Ioo_subset_Icc_self hu
  exact (L.normalized_speed hw).upper.trans
    ((Dominated.neg_left.mpr (scalar_size _ _)).mul_bound
      ((L.lateral_time hu).ratio_bound ((L.charged _ hw).positive.ne')))

lemma drive_rate (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : (D.spot u).P C ≲ₐ R) (hg : P.G (D.spot u) ≲ₐ R) (ht : T*C.l₀ i (D.spot u) ≲ₐ R) :
    -C.sign*(D.time*(D.spot u).Xrate (C.vector i)) -
      (D.spot u).drive P i T * D.logSpeed C i u ≪ₐ R := by
  have hw := Ioo_subset_Icc_self hu
  have h := L.charged _ hw
  have hm := Spot.mass_bound hp (h.q_size hp hg ht)
  have he := h.transverse_rate hm hg ht (L.height_small hw)
  have hn : C.l₀ i (D.spot u) ≠ 0 := h.positive.ne'
  have hb := (L.lateral_time hu).ratio_bound hn
  have hv : -C.sign*(D.time/C.l₀ i (D.spot u)) ≲ₐ 1 :=
    (Dominated.neg_left.mpr (scalar_size _ _)).mul_bound hb
  have ha := Faint.unit_mul hv he
  rw [mul_sub,mul_assoc,← mul_assoc (_/_),div_mul_cancel₀ _ hn,mul_comm (-C.sign * (_/_))] at ha
  apply ha.step
  rw [← mul_sub]
  have hh := (L.normalized_speed hw).symm.error.trans (L.log_bound hu)
  exact (Spot.drive_bound hg ht).mul_small hh

end Phase
end Leg
end FastSector

end STLC3
