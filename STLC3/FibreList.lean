/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreBoundary
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Rel
variable {P : E × ℝ → Prop}

lemma fibre_closure (h : Rel P) :
    Rel (fun z : E × ℝ => z.2 ∈ closure {y | P (z.1,y)}) := by
  have v := Func.fst (E := (E × ℝ) × ℝ) (F := ℝ)
  have x := Func.fst.comp (Func.fst.comp v)
  have y := Func.snd.comp (Func.fst.comp v)
  have r := Func.snd.comp v
  have z := Func.snd (E := (E × ℝ) × ℝ) (F := ℝ)
  have ht := ((h.comp (x.prod z)).and ((y.sub z).abs.lt r)).ex
  apply (((Func.const 0).lt Func.snd).imp ht).univ.congr
  intro u
  simp only [Metric.mem_closure_iff,mem_ofPred_eq,Real.dist_eq]

lemma fibre_frontier (h : Rel P) :
    Rel (fun z : E × ℝ => z.2 ∈ frontier {y | P (z.1,y)}) := by
  apply (h.fibre_closure.and h.neg.fibre_closure).congr
  intro u
  rw [frontier_eq_closure_inter_closure]
  rfl

theorem enumerate (h : Rel P) {n : ℕ} (hn : ∀ x, {y | P (x,y)}.encard ≤ n) :
    ∃ f : Fin n → E → ℝ, (∀ i, Func (f i)) ∧ ∀ x y, P (x,y) → ∃ i, y = f i x := by
  induction n generalizing P with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
    intro x y hy
    have he := (show {z | P (x,z)}.Nonempty from ⟨y,hy⟩).encard_pos
    exact (he.not_ge (by simpa using hn x)).elim
  | succ n ih =>
    let f := fun x => sSup {y | P (x,y)}
    let Q := fun z : E × ℝ => P z ∧ ¬z.2 = f z.1
    have hf : Func f := h.sup
    have hQ : Rel Q := h.and (Func.snd.eq (hf.comp Func.fst)).neg
    have hb (x : E) : {y | Q (x,y)}.encard ≤ n := by
      by_cases he : {y | P (x,y)}.Nonempty
      · have hm : f x ∈ {y | P (x,y)} := (finite_of_encard_le_coe (hn x)).isCompact.sSup_mem he
        have hc := (encard_sdiff_add_encard_of_subset (singleton_subset_iff.mpr hm)).trans_le (hn x)
        rw [encard_singleton,Nat.cast_succ] at hc
        exact (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp hc
      have ht : {y | Q (x,y)} = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ => he ⟨y,hy.1⟩
      simp [ht]
    obtain ⟨g,hg,hg'⟩ := ih hQ hb
    refine ⟨Fin.cons f g,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hf
      | succ i => simpa using hg i
    intro x y hy
    by_cases hh : y = f x
    · exact ⟨0,hh⟩
    obtain ⟨i,hi⟩ := hg' x y ⟨hy,hh⟩
    exact ⟨i.succ,by simpa using hi⟩

theorem boundary_list (h : Rel P) :
    ∃ n : ℕ, ∃ f : Fin n → E → ℝ, (∀ i, Func (f i)) ∧
      ∀ x y, y ∈ frontier {z | P (x,z)} → ∃ i, y = f i x := by
  obtain ⟨n,hn⟩ := h.uniform_boundary
  exact ⟨n,h.fibre_frontier.enumerate hn⟩

end Rel
end Tame
end STLC3
