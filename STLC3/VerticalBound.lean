/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalUnits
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


lemma p_rate (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : (D.spot u).P C ≲ₐ R) (hg : P.G (D.spot u) ≪ₐ R)
    (ht : T*C.l₀ i (D.spot u) ≪ₐ R) :
    D.time*(D.spot u).Xrate (C.vector i) ≪ₐ R := by
  have hv := Ioo_subset_Icc_self hu
  have h := L.charged _ hv
  have hm := Spot.mass_bound hp (h.q_size hp hg.weak ht.weak)
  have he := (h.transverse_rate hm hg.weak ht.weak (L.height_small hv)).add
    (Spot.drive_small hg ht)
  rw [sub_add_cancel] at he
  exact ((L.lateral_time hu).mul_right _).faint he

lemma p_bound (hg : ∀ w ∈ Ioo (0:ℝ) 1, P.G (D.spot w) ≲ₐ R)
    (ht : ∀ w ∈ Ioo (0:ℝ) 1, T*C.l₀ i (D.spot w) ≲ₐ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hp : (D.spot v).P C ≲ₐ R) :
    (D.spot u).P C ≲ₐ R := by
  obtain ⟨z,hz,hh⟩ := L.first_rate.highest
  refine ((D.spot u).p_size C).1.trans ((hh _ hu).trans ?_)
  by_contra hn
  have he := smaller hn
  have hy := L.first_rate.inner_small (fun w hw => L.p_rate hw
    (((D.spot w).p_size C).1.trans (hh w (Ioo_subset_Icc_self hw)))
    ((hg w hw).faint he) ((ht w hw).faint he)) hz hv
  exact hn (hy.reverse.close.2.trans (((D.spot v).p_size C).2.trans hp))

lemma p_minor (hg : ∀ w ∈ Ioo (0:ℝ) 1, P.G (D.spot w) ≪ₐ R)
    (ht : ∀ w ∈ Ioo (0:ℝ) 1, T*C.l₀ i (D.spot w) ≪ₐ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hp : (D.spot v).P C ≲ₐ R) :
    (D.spot u).P C - (D.spot v).P C ≪ₐ R := by
  rw [Spot.P,Spot.P,← mul_sub]
  apply Faint.unit_mul (Dominated.neg_left.mpr (scalar_size _ _))
  exact L.first_rate.inner_small (fun w hw => L.p_rate hw
    (L.p_bound (fun _ h => (hg _ h).weak) (fun _ h => (ht _ h).weak) (Ioo_subset_Icc_self hw)
      hv hp) (hg w hw) (ht w hw)) hu hv

end Phase
end Leg
end FastSector

end STLC3
