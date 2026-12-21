/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CrossCoords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {r x y t d a σ : ℝ} {j} {l : Fin n}

open STLC3.Crossing
variable {p q p' q' : State → ℝ}

variable {f}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma positive_pair (a : f.Pick j) (hj : f.Live j) (hp : Level F p) (hq : Level F q)
    (hn : wedge F p q ≠ 0) (hσ : f.turnSign j = σ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < σ*wedge F p q * projected (plane p q) a.visit.q (X.vertex (i j)) t := by
  have ha := plane_an hp.analytic hq.analytic
  have hw := hp.area_pair hq
  have he := A.sign_projection hj ha (hp.flat_pair hq) (by rwa [hw])
  filter_upwards [a.visit.right.eventually he,a.inside,a.positive,a.project_eq ha]
    with t hs ht hv hu
  have hh := hs _ ht.2
  rw [hw,hσ] at hh
  rw [hu,mul_left_comm]
  exact mul_pos hv hh

lemma positive_axis (hj : f.Live j) (hp : Level F p) (hq : Level F q)
    (hn : wedge F p q ≠ 0) (hσ : f.turnSign j = σ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      q (f.strip j (s,r)) ≠ 0 ∨
        0 < σ*wedge F p q*p (f.strip j (s,r)) *
          fderiv ℝ q (f.strip j (s,r)) (X.vertex (i j) (f.strip j (s,r))) := by
  have hs := f.strip_analytic j
  have hz := f.strip_zero j
  have hq' := hq.analytic.comp_of_eq hs hz
  have h₁ := (analyticAt_const (v := σ*wedge F p q)).fun_mul (hp.analytic.comp_of_eq hs hz)
  have h₂ := analytic_eval (hq.analytic.fderiv.comp_of_eq hs hz)
    ((X.velocity_analytic (corner (i j))).comp_of_eq hs hz)
  apply check_slot (f := f) (j := j) ((FiniteTest.eq hq' analyticAt_const).neg.or
    (FiniteTest.lt analyticAt_const (h₁.fun_mul h₂)))
  intro a
  have he := hq.analytic.comp_of_eq a.visit.q_analytic a.visit.q_zero
  rcases he.eventually_eq_zero_or_eventually_ne_zero with h|h
  · have h' := hp.normal_sign hq a.visit.q_analytic a.visit.q_zero
      (h.filter_mono nhdsWithin_le_nhds) (A.positive_pair a hj hp hq hn hσ)
    exact h'.mono fun _ hh => Or.inr hh
  exact (h.filter_mono (nhdsGT_le_nhdsNE _)).mono fun _ hh => Or.inl hh

theorem axes (hp : Level F p) (hq : Level F q) (hn : wedge F p q ≠ 0)
    (hσ : ∀ j, f.Live j → f.turnSign j = σ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.Ascends s (fun y => σ*wedge F p q*p y) q := by
  apply eventually_all.mpr
  intro j
  by_cases hj : f.Live j
  · have ht := (f.strip_analytic j).continuousAt.tendsto
    rw [f.strip_zero] at ht
    have hh := shrink f j (p := fun z =>
      HasDerivAt (fun t => f.strip j (z.1,t)) (X.vertex (i j) (f.strip j z)) z.2 ∧
      AnalyticAt ℝ p (f.strip j z) ∧ AnalyticAt ℝ q (f.strip j z))
      (((f.strip_velocity j).and (ht.eventually (hp.analytic.eventually_analyticAt.and
        hq.analytic.eventually_analyticAt))).mono fun _ h _ => h)
    filter_upwards [A.positive_axis hj hp hq hn (hσ _ hj),hh] with s hs h _ r hr hz
    obtain ⟨hd,hp',hq'⟩ := h _ hr
    have h₁ := (hp'.differentiableAt.hasFDerivAt.comp_hasDerivAt r hd).const_mul (σ*wedge F p q)
    have h₂ := hq'.differentiableAt.hasFDerivAt.comp_hasDerivAt r hd
    refine ⟨_,?_,h₁.fun_mul h₂⟩
    simp only [Function.comp_apply,hz,mul_zero,zero_add]
    exact (hs r hr).resolve_left (not_not.mpr hz)
  exact Eventually.of_forall fun _ h => (hj h).elim

/-- Interlacing for transverse analytic levels in any fixed frame.
The first level can be chosen separately for each comparison. -/
theorem interlace (hc : f.Common) (hp : Level F p) (hq : Level F q)
    (hn : wedge F p q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      STLC3.Crossing.Separated (f.duration s) (p ∘ f.walk s) (q ∘ f.walk s) := by
  obtain ⟨σ,hσ,hs⟩ := hc
  have he : σ*wedge F p q ≠ 0 := mul_ne_zero (by rcases hσ with h|h <;> simp [h]) hn
  have hh := Hierarchy.Family.separated
    ((analyticAt_const (v := σ*wedge F p q)).fun_mul hp.analytic)
    hq.analytic (A.axes hp hq hn hs)
  filter_upwards [hh] with s h
  exact STLC3.Crossing.Separated.cancel (p := p ∘ f.walk s) h he

end Scene
end Hierarchy.Family
end STLC3
