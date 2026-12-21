/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NarrowMoment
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
variable (L : D.Phase P i true M T) (hn : C.ε < 0)
    {J : Individual C i} (hj : ∀ w ∈ Icc (0:ℝ) 1, J.Leads (D.spot w))
include L hn

lemma radius_step (hu : u ∈ Icc (0:ℝ) 1) : (D.spot u).x ≲ₐ (D.spot 0).x :=
  below (L.basic _ hu).xp.le (L.direct_x.mono C.ε_ne hu (left_mem_Icc.mpr zero_le_one)
    (mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.mpr hu.1)))

include hj

lemma read_step (hu : u ∈ Icc (0:ℝ) 1) :
    (D.spot u).atPlane (C.G i) ≲ₐ (D.spot 0).atPlane (C.G i) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine ((hj u hu).read (L.basic _ hu)).upper.trans (Dominated.trans ?_
    ((hj 0 h₀).read (L.basic _ h₀)).lower)
  exact (((L.radius_step hn hu).pow J.key.1).mul
    ((L.fix_y hu h₀).upper.pow J.key.2)).mul_left _

lemma narrowed (hc : (D.spot 0).Holding R) (ht : T*(D.spot 0).x ≪ₐ R)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (D.spot u).x*(D.spot u).atPlane (C.G i) ≪ₐ R := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have he := (L.point _ h₀).level_rate L.radial_class.1 (L.radial_class.2 _ h₀)
  exact ((L.radius_step hn hu).mul (L.read_step hn hj hu)).faint
    ((L.charged _ h₀).individual_trace he.1 hc.row hc.col hc.level ht)

lemma narrow (hc : (D.spot 0).Holding R) (ht : T*(D.spot 0).x ≪ₐ R)
    (hu : u ∈ Icc (0:ℝ) 1) : (D.spot 0).Carry (D.spot u) R := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hg := fun w hw => L.narrowed hn hj hc ht (u := w) hw
  have hp := fun w hw => ((L.radius_step hn (u := w) hw).mul_left T).faint ht
  have hz : ∀ w ∈ Icc (0:ℝ) 1, (D.spot w).z - (D.spot 0).z ≪ₐ R := by
    intro w hw
    apply L.climb.inner_keep _ hw h₀ hc.level
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    exact ((L.radial_time hs).mul_right _).faint
      ((L.charged s hs').narrow_height (left_abs _ _) ((hg _ hs').trans (right_abs _ _)))
  have hb := fun w hw => add_diff (hz w hw).weak hc.level
  have hy : (D.spot u).Yp - (D.spot 0).Yp ≪ₐ R := by
    apply L.second_rate.inner_keep _ hu h₀ hc.col
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have he := (L.point _ hs').level_rate L.radial_class.1 (L.radial_class.2 _ hs')
    exact ((L.radial_time hs).mul_right _).faint
      ((L.charged s hs').narrow_rate he.1 (left_abs _ _) ((hb _ hs').trans (right_abs _ _))
        ((hg _ hs').trans (right_abs _ _)) ((hp _ hs').trans (right_abs _ _)))
  have he := (L.point _ hu).level_rate L.radial_class.1 (L.radial_class.2 _ hu)
  have hc' := L.charged u hu
  refine ⟨⟨?_,add_diff hy.weak hc.col,hb _ hu⟩,hy,hz _ hu⟩
  exact hc'.individual_radius he.1 (add_diff hy.weak hc.col)
    (hc'.narrow_height (hb _ hu) (hg _ hu)) (hp _ hu)

end Phase
end Leg
end FastSector

end STLC3
