/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

open Position
variable {S₀ : Space → ℝ} {e : ℝ → ℝ} {l : ℝ}

def rectangle (C : ℝ) := Icc (0:ℝ) 2 ×ˢ Icc (-C) C

lemma compact_rectangle (C : ℝ) : IsCompact (rectangle C) := isCompact_Icc.prod isCompact_Icc

/-- Uniform analytic limit of the rescaled height slope. -/
structure Scaled (S : Space → ℝ) (C l : ℝ) : Prop where
  regular : ∀ y ∈ rectangle C, AnalyticAt ℝ S (0,y)
  constant : ∀ y ∈ rectangle C, ∀ᶠ z in 𝓝 y, S (0,z) = l

def vertical (S : Space → ℝ) (w : Space) := fderiv ℝ S w (0,0,1)

lemma vertical_deriv (h : AnalyticAt ℝ S₀ (t,a,z)) :
    HasDerivAt (fun z => S₀ (t,a,z)) (vertical S₀ (t,a,z)) z :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (t,a,r)) z
    ((hasDerivAt_const z t).prodMk ((hasDerivAt_const z a).prodMk (hasDerivAt_id' z)))

namespace Scaled
lemma zero (h : Scaled S₀ C l) {y : ℝ × ℝ} (hy : y ∈ rectangle C) :
    vertical S₀ (0,y) = 0 := by
  have ht : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (vertical_deriv (h.regular y hy)).unique
    ((hasDerivAt_const y.2 l).congr_of_eventuallyEq (ht.eventually (h.constant _ hy)))

lemma tube_bound (h : Scaled S₀ C l) (hm : |l| < M) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ rectangle C, AnalyticAt ℝ S₀ (r,y) ∧
      |S₀ (r,y)| ≤ M ∧ ‖vertical S₀ (r,y)‖ ≤ 1/10 := by
  apply tube (P := fun p => AnalyticAt ℝ S₀ p ∧ |S₀ p| ≤ M ∧ ‖vertical S₀ p‖ ≤ 1/10)
    (compact_rectangle C)
  intro y hy
  have hs := h.regular y hy
  have hv : AnalyticAt ℝ (vertical S₀) (0,y) := analytic_eval hs.fderiv analyticAt_const
  have ha : |S₀ (0,y)| < M := by rw [(h.constant _ hy).self_of_nhds]; exact hm
  have hb : ‖vertical S₀ (0,y)‖ < 1/10 := by rw [h.zero hy,norm_zero]; norm_num
  filter_upwards [hs.eventually_analyticAt,hs.continuousAt.abs.eventually_lt_const ha,
    hv.continuousAt.norm.eventually_lt_const hb] with p hp ha hb
  exact ⟨hp,ha.le,hb.le⟩

lemma extend (h : Scaled S₀ C l) :
    ∃ S' : Space → ℝ, Func S' ∧ Scaled S' C l ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ rectangle C, S' (r,y) = S₀ (r,y) := by
  obtain ⟨g,hg,he⟩ := near_compact
    ((isCompact_singleton (x := (0:ℝ))).prod (compact_rectangle C)) (f := S₀)
    (by rintro ⟨r,y⟩ ⟨(rfl : r = 0),hy⟩; exact h.regular _ hy)
  have hh (y) (hy : y ∈ rectangle C) := he (0,y) ⟨rfl,hy⟩
  refine ⟨g,hg,⟨fun y hy => (h.regular y hy).congr (hh _ hy),?_⟩,?_⟩
  · intro y hy
    have ht : Tendsto (fun z => ((0:ℝ),z)) (𝓝 y) (𝓝 (0,y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hh _ hy),h.constant _ hy] with z he hz
    exact he.symm.trans hz
  exact tube (P := fun p => g p = S₀ p) (compact_rectangle C) fun y hy => (hh y hy).symm

end Scaled
end MonotoneChart
end STLC3
