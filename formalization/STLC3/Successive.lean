/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerTrack
public import STLC3.TameDerivative

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Tame
variable {D k : ℕ} {R S : Times D → Prop} {d : Fin D}
    {p y : Fin D → ℕ}

/-- Replace coordinate k of the layer vector. -/
def enter (k : ℕ) (h : Times D) (r : ℝ) : Times D :=
  fun i => if i.val = k then r else h i

lemma enter_rel (hr : Rel R) (k : ℕ) : Rel (fun z : Times D × ℝ => R (enter k z.1 z.2)) := by
  apply hr.comp
  apply Func.pi
  intro i
  by_cases h : i.val = k
  · simpa only [enter,ite_eq_left h] using (Func.snd (E := Times D) (F := ℝ))
  simpa only [enter,ite_eq_right h] using (Func.fst (E := Times D) (F := ℝ)).coord i

/-- Successive eventual truth. The first coordinate to be chosen,
index zero, is held fixed while later coordinates go to zero. -/
def Levels (k : ℕ) : (Times D → Prop) → Prop :=
  Nat.rec (motive := fun _ => (Times D → Prop) → Prop)
    (fun P => P 1)
    (fun r prev P => prev (fun h => ∀ᶠ t in 𝓝[>] (0:ℝ), P (enter r h t))) k

lemma levels_succ : Levels (k+1) R ↔
    Levels k (fun h => ∀ᶠ t in 𝓝[>] (0:ℝ), R (enter k h t)) := Iff.rfl

lemma Levels.mono (h : Levels k R) (he : ∀ y, R y → S y) : Levels k S := by
  induction k generalizing R S with
  | zero => exact he 1 h
  | succ k ih =>
    rw [levels_succ] at h ⊢
    exact ih h (fun _ hy => hy.mono fun _ hr => he _ hr)

theorem levels_valid (k D : ℕ) : Levels k (Valid (D := D)) := by
  induction k with
  | zero => exact show Valid (1:Times D) from fun _ => ⟨one_pos,le_rfl⟩
  | succ k ih =>
    rw [levels_succ]
    apply ih.mono
    intro h hh
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht i
    unfold enter
    split
    · exact ⟨ht.1,ht.2.le⟩
    exact hh i

theorem levels_choose {ι : Type} [Finite ι] {P : ι → Times D → Prop}
    (hp : ∀ i, Rel (P i)) (he : Levels k (fun h => ∃ i, P i h)) :
    ∃ i, Levels k (P i) := by
  induction k generalizing P with
  | zero => exact he
  | succ k ih =>
    let M := fun i (h : Times D) => ∀ᶠ r in 𝓝[>] (0:ℝ), P i (enter k h r)
    have hm : ∀ i, Rel (M i) := fun i => (enter_rel (hp i) k).right
    have hv : Levels k (fun h => ∃ i, M i h) := by
      apply (levels_succ.mp he).mono
      intro h hh
      obtain ⟨i,hi⟩ := frequently_exists.mp hh.frequently
      exact ⟨i,(enter_rel (hp i) k).upgrade (x := h) hi⟩
    obtain ⟨i,hi⟩ := ih hm hv
    exact ⟨i,levels_succ.mpr hi⟩

lemma Levels.freeze (he : Levels k R) :
    ∃ y : Fin D → ℕ, (∀ i, k ≤ i.val → y i = 0) ∧ R (reciprocal y) := by
  induction k generalizing R with
  | zero =>
    refine ⟨0,fun _ _ => rfl,?_⟩
    rw [show reciprocal (0 : Fin D → ℕ) = 1 by ext; simp [reciprocal]]
    exact he
  | succ k ih =>
    obtain ⟨y,hy,ht⟩ := ih (levels_succ.mp he)
    have hl : Tendsto (fun r : ℕ => 1/((r:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun r => show 0 < 1/((r:ℝ)+1) by positivity⟩
    obtain ⟨m,hm⟩ := (hl.eventually ht).exists
    let z := fun i : Fin D => if i.val = k then m else y i
    refine ⟨z,fun i hi => (ite_eq_right (by omega : i.val ≠ k)).trans (hy i (by omega)),?_⟩
    rw [show reciprocal z = enter k (reciprocal y) (1 / ((m:ℝ)+1)) by
      ext i; unfold enter reciprocal z; split <;> rfl]
    exact hm

end Hierarchy
end STLC3
