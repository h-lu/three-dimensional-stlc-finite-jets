/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrontAppend
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
variable {m n : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {R : ℝ}

lemma Tame.Func.sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {f : ι → E → ℝ} (hf : ∀ i, Func (f i)) :
    Func (fun x => ∑ i, f i x) := fun _ _ K x hx =>
  K.tuple_scalar (K.sum Finset.univ (a := fun i a => f i (x a))
    (fun i => (hf i K hx).scalar))

def slotTest (j : Fin n → Label m) (z : ℝ × (Fin n → ℝ)) :=
  (slots j).Positive z.2 ∧ (slots j).time z.2 ≤ z.1

lemma slot_rel (j : Fin n → Label m) : Rel (slotTest j) := by
  have ht (i : Fin n) : Func (fun z : ℝ × (Fin n → ℝ) => z.2 i) :=
    (Func.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).comp Func.snd
  refine ((Rel.all fun i => (Func.const 0).le (ht i)).and ((Func.sum ht).le Func.fst)).congr ?_
  intro z
  simp [slotTest,Word.Positive,slots,List.mem_ofFn,Word.time,List.map_ofFn,List.sum_ofFn]

namespace System.Front
variable {S : ℝ → Set State}

theorem word (h : X.Front L R S) (j : Fin n → Label m) :
    X.Front L R (image S (slotTest j) (fun z => X.run (slots j) z.1 z.2)) := by
  apply h.append (slot_rel j) (X.run_analytic (slots_based j)) (X.run_zero (slots_based j))
    (D := 1) one_pos
  · exact Eventually.of_forall fun _ _ hp =>
      (slots_norm hp.1).trans (hp.2.trans_eq (one_mul _).symm)
  obtain ⟨δ,hδ,hr⟩ := Route.word (E := Fin n → ℝ) X L R
  obtain ⟨C,hc,hs⟩ := h.budget
  have hm := X.region.Mpos
  filter_upwards [hs,Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT (div_pos hδ (add_pos hc hm))]
    with t ht ht' ht'' z hz hp
  have hh : ‖z.2‖ + X.region.M*(slots j).time z.1 ≤ δ := by
    have h₁ := (lt_div_iff₀ (add_pos hc hm)).mp ht''.2
    linarith only [h₁,(ht _ hz).1,mul_le_mul_of_nonneg_left hp.2 hm.le]
  exact ⟨_,_,hr hp.1 (hp.2.trans ht'.2.le) hh,by rw [add_zero,one_mul]; exact hp.2⟩

def jumpTest (L : State →L[ℝ] ℝ) (R : ℝ) (z : ℝ × State) :=
  0 ≤ L z.2 ∧ ‖z.2‖ ≤ R*L z.2 ∧ ‖z.2‖ + L z.2 ≤ z.1

lemma jump_rel (L : State →L[ℝ] ℝ) (R : ℝ) : Rel (jumpTest L R) := by
  have u := Func.snd (E := ℝ) (F := State)
  have v := (Func.linear L).comp u
  exact ((Func.const 0).le v).and ((u.norm.le ((Func.const R).mul v)).and
    ((u.norm.add v).le Func.fst))

theorem jump (h : X.Front L R S) :
    X.Front L R (image S (jumpTest L R) (fun z => z.2+z.1)) := by
  apply h.append (jump_rel L R) ((analytic_snd _).fun_add (analytic_fst _)) (by simp)
    (D := 1) one_pos
  · exact Eventually.of_forall fun _ _ hp =>
      (le_add_of_nonneg_right hp.1).trans (hp.2.2.trans_eq (one_mul _).symm)
  apply Eventually.of_forall
  intro t z _ hz
  have he : X.Route L R z.2 (z.2+z.1) 0 (L z.1) 0 := by
    have hv := Route.jump (X := X) (L := L) (R := R) (a := z.2) (b := z.2+z.1)
      (by simpa using hz.2.1) (by simpa using hz.1)
    simpa using hv
  exact ⟨_,_,he,by rw [zero_add,one_mul]; exact (le_add_of_nonneg_left (norm_nonneg _)).trans hz.2.2⟩

end System.Front
end STLC3
