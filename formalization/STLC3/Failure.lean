/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GapTest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m}

namespace Frame
variable {A : PriceData X} {B : PriceData X.opposite} {F : Frame} {b : ℝ≥0} {k ε : ℝ}

/-- A violation at tolerance ε, in the coordinates of the violated graph.
The function g is the nonnegative gap, common to the two time directions. -/
structure Violation (F : Frame) (D : PriceData X) (g : ℝ → Plane → ℝ)
    (b : ℝ≥0) (j : Label m) (ε l : ℝ) (x : Plane) : Prop where
  price : l ∈ Ioo 0 ε
  point : ‖x‖ < ε
  gap : g l x < ε*l
  deriv : DifferentiableAt ℝ (D.value F b l) x
  bad : F.residual (fderiv ℝ (D.value F b l) x) (X.vertex j) x
    (D.value F b l x) < -(ε⁻¹*l)

lemma lower_of_no_violation {D : PriceData X} {g : ℝ → Plane → ℝ} {l : ℝ} {x : Plane}
    (hl : l ∈ Ioo 0 ε) (hx : x ∈ ball 0 ε) (hg : g l x < ε*l)
    (hd : DifferentiableAt ℝ (D.value F b l) x)
    (h : ¬ ∃ j, F.Violation D g b j ε l x) :
    F.LowerAt X (D.value F b l) (ε⁻¹*l) x := by
  refine ⟨_,hd.hasFDerivAt,fun j => le_of_not_gt fun hj => ?_⟩
  exact h ⟨j,hl,by simpa using hx,hg,hd,hj⟩

/-- In the presence of STLC, the graphs cannot satisfy the lower
inequalities off a null set. For each tolerance one parameter has a
positive-measure set of violations at differentiability points. -/
theorem Separated.violations (h : F.Separated A B b k) (hk : 0 < k) (hb : 0 < b)
    (hst : X.STLC) (hε : 0 < ε) :
    ∃ l ∈ Ioo 0 ε, ∃ᶠ x in ae (volume : Measure Plane),
      (∃ j, F.Violation A (F.gap A B b) b j ε l x) ∨
      (∃ j, F.flip.Violation B (F.gap A B b) b j ε l x) := by
  by_contra hn
  have hh (l : ℝ) (hl : l ∈ Ioo 0 ε) :
      ∀ᵐ x ∂(volume : Measure Plane),
        ¬ ((∃ j, F.Violation A (F.gap A B b) b j ε l x) ∨
          (∃ j, F.flip.Violation B (F.gap A B b) b j ε l x)) :=
    not_frequently.mp (fun he => hn ⟨l,hl,he⟩)
  refine Graphs.not_stlc (F := F) (X := X) ⟨b,ε,ε⁻¹,hb,hε,inv_pos.mpr hε,
    A.value F b,fun l => -B.value F.flip b l,
    (A.continuous F b).continuousOn,(B.continuous F.flip b).neg.continuousOn,
    fun l _ => (A.lipschitz F b l).lipschitzOnWith,
    fun l _ => (B.lipschitz F.flip b l).neg.lipschitzOnWith,
    fun _ hl => (h.zero hk.le hl.1.le).1,fun _ hl => ?_,
    fun _ hl x _ => h.ordered hk.le hl.1.le x,?_⟩ hst
  · exact neg_eq_zero.mpr (h.zero hk.le hl.1.le).2
  · intro l hl
    filter_upwards [hh l hl,A.ae_deriv F b l,B.ae_deriv F.flip b l] with x hn hd hd'
    intro hx hg
    have hg' : F.gap A B b l x < ε*l := by
      simpa only [gap,Pi.neg_apply,sub_neg_eq_add] using hg
    exact ⟨lower_of_no_violation hl hx hg' hd (not_or.mp hn).1,
      (lower_of_no_violation hl hx hg' hd' (not_or.mp hn).2).flip_neg⟩

/-- Fix the time direction and the vertex *before* taking arbitrarily
small tolerances. No regularity with respect to prices is assumed here. -/
theorem Separated.fixed_letter (h : F.Separated A B b k) (hk : 0 < k) (hb : 0 < b)
    (hst : X.STLC) :
    (∃ j, ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ l x, F.Violation A (F.gap A B b) b j ε l x) ∨
    (∃ j, ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ l x, F.flip.Violation B (F.gap A B b) b j ε l x) := by
  rw [← frequently_exists,← frequently_exists,← frequently_or_distrib]
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨l,_,h₁⟩ := h.violations hk hb hst hε
  obtain ⟨x,hx⟩ := h₁.exists
  rcases hx with ⟨j,hj⟩|⟨j,hj⟩
  · exact Or.inl ⟨j,l,x,hj⟩
  · exact Or.inr ⟨j,l,x,hj⟩

end Frame
end STLC3
