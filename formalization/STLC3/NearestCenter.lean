/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TimeSlide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι γ : Type} {u : Ultrafilter α} {b : ι → α → ℝ} {g : α → ℝ}
    {l : Filter γ} {K : Base l} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : γ → V} {f h : γ → ℝ}

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : γ → α} {p : α → E} {T H δ : α → ℝ}
    {w v : γ → ℝ}

lemma offset_relative (D : Slide u K z x)
    {a d : α → ℝ} {q : γ → ℝ} (ha : ∀ᶠ i in u, |d i| ≤ |a i|)
    (hq : Relative K z (fun i => a (x i)-d (x i)) q)
    (hf : Form K z v) (ht : Tendsto v l (𝓝 0)) :
    Relative K z (a ∘ x) (fun i => q i + d (x i)*(1+v i)) := by
  obtain ⟨W,hW,hW',he⟩ := hq
  have hh : ∀ᶠ i in u, |d i/a i| ≤ 1 := by
    filter_upwards [ha] with i hi
    by_cases h : a i = 0
    · simp [h]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr h),one_mul]
    exact hi
  have hb := D.scalar (c := fun i => d i / a i) hh
  obtain ⟨c,hc⟩ := hb.limit
  refine ⟨_,hW.add (hb.mul (((Form.const K D.small 1).add hf).sub hW)),?_,?_⟩
  · simpa using hW'.add (hc.mul ((ht.const_add 1).sub hW'))
  filter_upwards [D.limit.eventually ha,he] with i hi he
  dsimp
  rw [he]
  by_cases h : a (x i) = 0
  · simp [h] at hi
    simp [h,hi]
  field_simp
  ring

abbrev Graph (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {g : E → ℝ // Func g}

/-- At a nearest graph, the coefficient multiplying the vertical
change is bounded by one for every difference tested. -/
lemma nearest (u : Ultrafilter α) (p : α → E) (H : α → ℝ) (s : Finset (Atom E)) :
    ∃ B : E → ℝ, Func B ∧ (∀ᶠ i in u, |H i - B (p i)| ≤ |H i|) ∧
      ∀ j ∈ s, ∀ᶠ i in u, |H i - B (p i)| ≤ |H i - j.2.val (p i)| := by
  classical
  let t := insert (⟨fun _ => 0,Func.const 0⟩ : Graph E) (s.image Prod.snd)
  have h : ∀ᶠ i in u, ∃ B : ↥t, ∀ c ∈ t, |H i - B.val.val (p i)| ≤ |H i - c.val (p i)| := by
    apply Eventually.of_forall
    intro i
    obtain ⟨c,hc,hm⟩ := Finset.exists_min_image t (fun c => |H i - c.val (p i)|)
      (Finset.insert_nonempty _ _)
    exact ⟨⟨c,hc⟩,hm⟩
  obtain ⟨B,hB⟩ := Ultrafilter.eventually_exists_iff.mp h
  refine ⟨_,B.val.property,?_,fun j hj => hB.mono fun _ h =>
    h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hj))⟩
  filter_upwards [hB] with i hi
  simpa using hi _ (Finset.mem_insert_self _ _)

end Tame.Preparation
end STLC3
