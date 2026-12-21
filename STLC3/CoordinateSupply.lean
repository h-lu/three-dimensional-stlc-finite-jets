/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateSwitch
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

namespace Chart
open STLC3.System
variable {P : System.Supply X} {τ : ℝ}

lemma zero_lane : Position.Eligible (fun _ => 0) (fun t => 2*t) (fun _ => 0) := by
  refine ⟨FiniteGerm.const 0,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨le_rfl,mul_nonneg zero_le_two (le_of_lt ht)⟩

/-- A single compact family of actual reachable sources, chosen before
the tested position and height. The cutoff in T may depend on both. -/
theorem sources : ∃ P : X.Supply, G.Covers P := by
  obtain ⟨s,Z,hZ,hchoose⟩ := G.strip.actual_positions
  choose D hD using fun r : ↥s => G.graph_supply
    (Lane.of_eligible (hZ r).1) (hZ r).2
  obtain ⟨z,hz⟩ := G.strip.actual zero_lane
  obtain ⟨E,hE⟩ := G.graph_supply (Lane.of_eligible zero_lane) hz
  let P := E.union (Supply.pool D)
  refine ⟨extensions (i := i) (j := j) P,?_⟩
  unfold Covers
  filter_upwards [G.switch,hE,eventually_all.mpr hD] with τ hs he hd A H hA
  have h₀ (h : ∀ᶠ t in 𝓝[>] (0:ℝ), A t = 0) :
      ∀ᶠ T in 𝓝[>] (0:ℝ), G.Reaches ((extensions (i := i) (j := j) P).sets τ) T (A T)
        (height H T) := by
    have hh := hz.chase H hA.high (by
      filter_upwards [h,hA.side] with t ht ha
      rw [← ht]
      exact ha.2)
    filter_upwards [he,h,hh,G.height_bound hz,self_mem_nhdsWithin] with T he ht hh hv hp
    rw [ht]
    exact ⟨_,hv,mul_lt_mul_of_pos_left hh.1 hp,Or.inl (Or.inl he)⟩
  rcases one.sign hA.pos with h|h|h
  · exact h₀ h
  · obtain ⟨t,ht,ha⟩ := (h.and hA.side).exists
    exact (ht.not_ge ha.1.1).elim
  obtain ⟨r,_,hr⟩ := hchoose A H hA
  have hq := hs P A H r.val (Z r) hA (Lane.of_eligible (hZ r).1) (hZ r).2
    ((hd r).mono fun _ hh => Or.inr (Supply.in_pool D r τ hh)) hr
  exact h.mp hq

end Chart
end MonotoneChart
end STLC3
