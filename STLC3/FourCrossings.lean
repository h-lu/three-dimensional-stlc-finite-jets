/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CountZeros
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

lemma one_level (hc : f.Common) (hp : Level F p) (hq : Level F q)
    (hn : wedge F p q ≠ 0) (ha : a ≠ 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ Ioc 0 (f.duration s),
      q (f.walk s x) = 0 → a*p (f.walk s x) < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Few (f.duration s) (q ∘ f.walk s) 1 := by
  obtain ⟨σ,hσ,hs⟩ := hc
  let c' := σ*wedge F p q
  have h₁ : c' ≠ 0 := mul_ne_zero (by rcases hσ with h|h <;> simp [h]) hn
  have hr := f.walk_composed ((analyticAt_const (v := c')).fun_mul hp.analytic)
  filter_upwards [A.axes hp hq hn hs,f.dur_nonneg,f.live_iff,he,hr,f.walk_composed hq.analytic]
    with s hu ht hl h h' h''
  apply (hu.up ht hl).single h' h'' (show -a*c' ≠ 0 by exact mul_ne_zero (neg_ne_zero.mpr ha) h₁)
  intro x hx hq'
  have h₂ := mul_pos (neg_pos.mpr (h x hx hq')) (sq_pos_of_ne_zero h₁)
  change 0 < -a*c'*(c'*p (f.walk s x))
  nlinarith only [h₂]

lemma two_line (hc : f.Common) {v : Plane}
    (hv : det v (deriv A.stage.cut.arc 0) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Few (f.duration s) (line F v ∘ f.walk s) 2 := by
  obtain ⟨q,hq,hn,hh⟩ := slit F A.stage.cut.regular hv A.stage.cut.rad
  have hl := line_level F v
  have hm : wedge F q (line F v) ≠ 0 := by
    rw [show wedge F q (line F v) = -wedge F (line F v) q by unfold wedge; ring]
    exact neg_ne_zero.mpr hn
  have he := A.one_level hc hl hq hn hv (by
    filter_upwards [f.walk_small hh,A.avoids] with s h₁ h₂ x hx hz
    exact h₁ _ hz (h₂ x hx).2)
  filter_upwards [he,A.interlace hc hq hl hm] with s h₁ h₂
  exact h₂.few h₁

theorem three_level (hc : f.Common) (hq : Level F q) (hn : row F q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Few (f.duration s) (q ∘ f.walk s) 3 := by
  obtain ⟨v,hv,hv'⟩ := transversal A.stage.cut.regular.regular hn
  have hm : wedge F (line F v) q ≠ 0 := by rw [wedge_line]; exact neg_ne_zero.mpr hv'
  filter_upwards [A.two_line hc hv,A.interlace hc (line_level F v) hq hm] with s h₁ h₂
  exact h₂.few h₁

/-- Any fixed regular analytic level with horizontal differential
meets the entire word in at most four distinct elapsed times. -/
theorem four_crossings (hc : f.Common) (hq : Level F q) (hn : row F q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ R : Finset ℝ, R.card ≤ 4 ∧
      ∀ x ∈ Icc 0 (f.duration s), q (f.walk s x) = 0 → x ∈ R :=
  (A.three_level hc hq hn).mono fun _ h => h.closed

end Scene
end Hierarchy.Family
end STLC3
