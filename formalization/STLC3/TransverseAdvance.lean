/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransverseControl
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

variable {N : Value tiny}

lemma upper (hu : u ∈ Icc (0:ℝ) 1)
    (hy : ∀ w ∈ Icc (0:ℝ) 1, (D.spot w).y ≲ₐ (D.spot u).y)
    (hv : v ∈ Icc (0:ℝ) 1) (hb : (D.spot v).VBound P i T N) :
    (D.spot u).VBound P i T N := by
  refine ⟨L.charged _ hu,fun R hg hr ht => ?_⟩
  have ha w hw := (L.profile_compare hw hu (hy w hw)).trans hg
  have hc w hw := (L.cost_compare hw hu (hy w hw)).trans ht
  have hh := hb.control _ (ha _ hv) (((L.fix_x hv hu).upper.mul_left N).trans hr) (hc _ hv)
  have hp := L.p_bound (fun _ hw => ha _ (Ioo_subset_Icc_self hw))
    (fun _ hw => hc _ (Ioo_subset_Icc_self hw)) hu hv (((D.spot v).p_small C).trans hh)
  exact Spot.mass_bound hp ((L.charged _ hu).q_size hp hg ht)

lemma interior (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hb : (D.spot v).VBound P i T N) :
    (D.spot u).VBound P i T N := by
  have hw := Ioo_subset_Icc_self hu
  have hh := (L.vertical_speed L.vclass hw (L.low _ hw)).2 u hw
  exact L.upper hw (fun _ hw' => L.lateral.full (fun _ hv => (hh _ hv).1.mul_left _)
    (fun _ hv => (L.basic _ hv).yp) hu hw') hv hb

lemma y_rises (hn : C.ε < 0) (hu : u ∈ Icc (0:ℝ) 1) :
    (D.spot 0).y ≤ (D.spot u).y ∧ (D.spot u).y ≤ (D.spot 1).y := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp := neg_pos.mpr hn
  exact ⟨L.direct_y.mono hp.ne' h₀ hu (mul_nonneg hp.le (sub_nonneg.mpr hu.1)),
    L.direct_y.mono hp.ne' hu h₁ (mul_nonneg hp.le (sub_nonneg.mpr hu.2))⟩

lemma y_falls (hn : 0 < C.ε) (hu : u ∈ Icc (0:ℝ) 1) :
    (D.spot 1).y ≤ (D.spot u).y ∧ (D.spot u).y ≤ (D.spot 0).y := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp := neg_neg_of_pos hn
  exact ⟨L.direct_y.mono hp.ne h₁ hu (mul_nonneg_of_nonpos_of_nonpos hp.le (sub_nonpos.mpr hu.2)),
    L.direct_y.mono hp.ne hu h₀ (mul_nonneg_of_nonpos_of_nonpos hp.le (sub_nonpos.mpr hu.1))⟩

end Phase
end Leg
end FastSector

end STLC3
