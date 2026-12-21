/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α μ : ℝ} {R : System.Move} {d k₀ : ℕ}
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}


namespace GroupWord
variable (G : GroupWord f κ N) {u : ℝ → ℝ} {e : κ}
open FlowWord Tame Tame.Radius Tame.OnStrip

variable (A : f.Scene b α μ R k₀)


include A

lemma sign (x : Fin N) (hu : Inside u) :
    0 < scalar tiny (f.turnSign (G.idx x))*G.raw.det x u (G.raw.Y (G.l x)) := by
  rw [G.det_eq x hu,← along_const,← along_mul,along_pos]
  filter_upwards [G.fraction_inside x hu,tiny_pos,
    (A.sign_slot (G.live x)).filter_mono tiny_le] with s hs hp ht
  rw [mul_left_comm]
  exact mul_pos hp (ht _ hs)

lemma crossing (x : Fin N) (hu : Inside u) : mag tiny (fun s => F.P (G.raw.q x u s)) *
    G.raw.charge ≲ₐ G.raw.det x u (G.raw.Y (G.l x)) := by
  obtain ⟨C,_,ht⟩ := A.strong_slot (G.live x)
  apply ((same _).mul (G.charge_cost x)).trans
  rw [mag,← along_mul,G.det_eq x hu]
  apply Slot.limited (C := C)
  filter_upwards [G.fraction_inside x hu,ht.filter_mono tiny_le] with s hs he
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact he _ hs

lemma slow (x : Fin N) (ho : Function.Surjective G.l) (hc : f.Common)
    (hs : ∀ a, X.vertex (G.letter a) 0 = 0) : G.raw.Slow x := by
  have h₁ : Inside 1 := Eventually.of_forall fun _ => right_mem_Icc.mpr zero_le_one
  refine ⟨fun _ => X.velocity_analytic _,hs,fun y w _ => f.segment_state (G.idx y) w,
    fun y w _ => f.segment_zero (G.idx y) w,fun y w _ => f.segment_dual (G.idx y) w,?_,
    fun y => component f.dur_analytic (G.idx y),?_,fun y => f.live_pos (G.live y),?_,
    (G.drawn (G.l x)).linked,ho,G.positive,G.known,fun y => G.cost y h₁,
    fun y => G.charge A y h₁,G.plane A x,?_,fun y _ h => G.crossing A y h⟩
  · intro y w _
    simp [raw,segment_initial,covector,Frame.normal]
  · intro y
    simp [raw,segment,dur_zero]
  · intro y
    change ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ Icc (0:ℝ) 1,
      (f.segment (G.idx y)).Solves (X.vertex (G.letter (G.l y))) (s,w)
    rw [← G.tag]
    exact f.segment_solves _ (G.live y)
  obtain ⟨σ,_,hσ⟩ := hc
  refine ⟨σ,fun y _ h => ?_⟩
  rw [← hσ _ (G.live y)]
  exact G.sign A y h

end GroupWord
end Hierarchy.Family
end STLC3
