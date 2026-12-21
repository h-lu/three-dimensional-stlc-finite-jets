/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotAlign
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

def Common := ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ j, f.Live j → f.turnSign j = σ

namespace Visit
variable {f}
/-- Both strict inequalities refer to the same lift and normal. -/
structure Conflict (w : f.Visit) (V W : Field) : Prop where
  left : w.Negative V
  right : w.Negative W
  opposite : ∀ᶠ s in 𝓝[>] (0:ℝ), w.liftCross V s * w.liftCross W s < 0

lemma Conflict.swap {w : f.Visit} {V W : Field} (h : w.Conflict V W) :
    w.Conflict W V :=
  ⟨h.right,h.left,h.opposite.mono fun _ hs => by rwa [mul_comm]⟩

lemma Conflict.distinct {w : f.Visit} {V W : Field} (h : w.Conflict V W) : V ≠ W := by
  rintro rfl
  obtain ⟨s,hs⟩ := h.opposite.exists
  exact (mul_self_nonneg _).not_gt hs

end Visit

lemma neighbors (hn : ¬ f.Common) :
    ∃ j l, j < l ∧ f.Live j ∧ f.Live l ∧ (∀ r, j < r → r < l → ¬ f.Live r) ∧
      f.turnSign j ≠ f.turnSign l := by
  classical
  let s := Finset.univ.filter f.Live
  have hs : s.Nonempty := by
    by_contra he
    exact hn ⟨1,.inl rfl,fun j hj => (he ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim⟩
  let j := s.min' hs
  have hj : f.Live j := (Finset.mem_filter.mp (s.min'_mem hs)).2
  let t := s.filter (fun l => f.turnSign j ≠ f.turnSign l)
  have ht : t.Nonempty := by
    by_contra he
    refine hn ⟨_,f.turn_cases j,fun l hl => ?_⟩
    by_contra hh
    exact he ⟨l,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,Ne.symm hh⟩⟩
  let l := t.min' ht
  have hl := Finset.mem_filter.mp (t.min'_mem ht)
  have hjl : j < l := lt_of_le_of_ne (s.min'_le _ hl.1)
    (fun e => hl.2 (congrArg f.turnSign e))
  let v := s.filter (fun r => r < l)
  have hv : v.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨s.min'_mem hs,hjl⟩⟩
  let u := v.max' hv
  have hu := Finset.mem_filter.mp (v.max'_mem hv)
  refine ⟨u,l,hu.2,(Finset.mem_filter.mp hu.1).2,(Finset.mem_filter.mp hl.1).2,?_,?_⟩
  · intro r hr hr' hh
    exact hr.not_ge (v.le_max' r (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,hr'⟩))
  intro he
  have hut : u ∈ t := Finset.mem_filter.mpr ⟨hu.1,fun h => hl.2 (h.trans he)⟩
  exact hu.2.not_ge (t.min'_le u hut)

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

/-- If the signs fail to agree, a switch in the actual minimizing
word witnesses the failure. Dead slots do not affect the witness. -/
theorem conflict (hn : ¬ f.Common) :
    ∃ (w : f.Visit) (l r : Label m), w.Conflict (X.vertex l) (X.vertex r) := by
  obtain ⟨j,l,hjl,hj,hl,hz,he⟩ := f.neighbors hn
  have h₁ := Visit.after_slot (f := f) (j := j)
  have h₂ := Visit.after_next hjl hz
  have hp := Visit.switch_negative A.actual hjl hj hl hz
  refine ⟨Visit.after f j,i j,i l,hp.1,hp.2,?_⟩
  filter_upwards [A.sign_raised h₁ hj,A.sign_raised h₂ hl] with s h₃ h₄
  have h := mul_pos h₃ h₄
  rw [mul_mul_mul_comm] at h
  rcases f.turn_cases j with hu|hu <;> rcases f.turn_cases l with hv|hv <;>
    rw [hu,hv] at h he <;> simp_all only [one_mul,neg_one_mul,neg_pos,ne_eq,not_true_eq_false]

end Scene
end Hierarchy.Family
end STLC3
