/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β ι : Type} {u : Ultrafilter α} {v : Ultrafilter β}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : α × β → E} {H : (α × ℝ) × β → ℝ} {B : E × ℝ → ℝ}

abbrev Sample (α β : Type) := (α × ℝ) × β

def position (p : α × β → E) (B : E × ℝ → ℝ) (z : Sample α β × ℝ) :=
  B (param p z.1,centre z.1 + z.2)

def gap (p : α × β → E) (H : Sample α β → ℝ) (B : E × ℝ → ℝ) (i : Sample α β) :=
  H i - B (param p i,centre i)

def cell (p : α × β → E) (H : Sample α β → ℝ) (B : E × ℝ → ℝ)
    (z : Sample α β × ℝ × ℝ) : (E × ℝ) × ℝ :=
  ((param p z.1,centre z.1 + z.2.1),position p B (z.1,z.2.1) + gap p H B z.1*(1+z.2.2))

lemma position_common (u : Ultrafilter α) (v : Ultrafilter β)
    (p : α × β → E) (hb : Func B) : CommonForm (Centres u) v (position p B) := by
  let U := tower (Centres u) v
  have hh := (free u v p).relative (fixedSlide U ℝ) (pack_var U ℝ) tendsto_snd hb
  refine ⟨step,step_pos,?_⟩
  exact Relative.bulk (a := fun i => B (param p i,centre i)) hh

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cell_change {G : (E × ℝ) × ℝ → ℝ}
    (h : Rectangle (tower (Centres u) v) (param p) centre H (fun x => step x.1) B G) :
    Relative (fixed (tower (Centres u) v) (ℝ × ℝ)) Prod.snd
      (fun z => G ((param p z.1,centre z.1),H z.1)) (zoom step (G ∘ cell p H B)) := by
  let U := tower (Centres u) v
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M := ContinuousLinearMap.snd ℝ ℝ ℝ
  let w := (pack_var U (ℝ × ℝ)).linear L
  let y := (pack_var U (ℝ × ℝ)).linear M
  have ha := pack_scalar (ℝ × ℝ) (u := U) (C := 1) (a := fun x => step x.1)
    (Eventually.of_forall fun i => (abs_of_pos (step_pos _)).trans_le (step_le _))
  have hw := pack_limit w (A := 0) (by simp)
  have hy := pack_limit (ha.mul y) (A := 0) (by simp)
  exact h (fixedSlide U (ℝ × ℝ)) w hw (ha.mul y) hy

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cell_common {G : (E × ℝ) × ℝ → ℝ}
    (h : Rectangle (tower (Centres u) v) (param p) centre H (fun x => step x.1) B G) :
    CommonForm (Centres u) v (G ∘ cell p H B) := by
  have hh := cell_change h
  refine ⟨step,step_pos,?_⟩
  exact Relative.bulk (a := fun i => G ((param p i,centre i),H i)) hh

theorem rectangle [Fintype ι] (u : Ultrafilter α) (v : Ultrafilter β) (p : α × β → E)
    (H : Sample α β → ℝ) {G : ι → (E × ℝ) × ℝ → ℝ} (hg : ∀ j, Func (G j)) :
    ∃ B : E × ℝ → ℝ, Func B ∧ (∀ᶠ i in tower (Centres u) v, |gap p H B i| ≤ |H i|) ∧
      CommonForm (Centres u) v (position p B) ∧
      ∀ j, CommonForm (Centres u) v (G j ∘ cell p H B) := by
  obtain ⟨B,hB,h₀,hG⟩ := (free u v p).rectangle H hg
  exact ⟨B,hB,h₀,position_common u v p hB,fun j => cell_common (hG j)⟩

end Tame.Preparation
end STLC3
