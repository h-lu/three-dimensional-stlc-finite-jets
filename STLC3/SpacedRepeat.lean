/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

lemma repeated_indices {ι : Type} [Fintype ι] {N n : ℕ}
    (f : Fin n → ι) (hn : N * Fintype.card ι < n) :
    ∃ e : Fin (N+1) → Fin n, StrictMono e ∧ ∀ s t, f (e s) = f (e t) := by
  classical
  have hh : ∃ b, N < (Finset.univ.filter (fun a => f a = b)).card := by
    by_contra! h
    have hb := Finset.card_le_mul_card_image (f := f) Finset.univ N (fun b _ => h b)
    have hc := hb.trans (Nat.mul_le_mul_left N (Finset.card_le_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact hn.not_ge hc
  obtain ⟨b,hb⟩ := hh
  let S := Finset.univ.filter fun a => f a = b
  let e : Fin (N+1) → Fin S.card := fun s => ⟨s.val,s.isLt.trans_le hb⟩
  have he : StrictMono e := fun _ _ hs => hs
  have hmem (s) : f (S.orderEmbOfFin rfl (e s)) = b :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl (e s))).2
  exact ⟨S.orderEmbOfFin rfl ∘ e,(S.orderEmbOfFin rfl).strictMono.comp he,
    fun s t => (hmem s).trans (hmem t).symm⟩

lemma spaced_repeat {ι κ : Type} [Fintype ι] {l r N k : ℕ}
    (f : κ → ι) (hl : l + spaced (N * Fintype.card ι) k ≤ r) (P : ℕ → κ → Prop)
    (h : ∀ c, l ≤ c → c+k ≤ r → ∃ j, P c j) :
    ∃ (c : Fin (N+1) → ℕ) (p : Fin (N+1) → κ),
      (∀ s, l ≤ c s ∧ c s + k ≤ r ∧ P (c s) (p s)) ∧
      (∀ s t, s < t → c s + k < c t) ∧ ∀ s t, f (p s) = f (p t) := by
  let F : Fin (N * Fintype.card ι + 1) → ℕ := fun i => l + i.val*(k+1)
  have h₁ (i) : l ≤ F i := Nat.le_add_right _ _
  have h₂ (i) : F i+k ≤ r := by
    have he := Nat.mul_le_mul_right (k+1) i.isLt
    rw [Nat.succ_mul] at he
    unfold F
    unfold spaced at hl
    omega
  choose T hT using fun i => h (F i) (h₁ i) (h₂ i)
  obtain ⟨e,he,hf⟩ := repeated_indices (f ∘ T) (Nat.lt_succ_self (N * Fintype.card ι))
  refine ⟨F ∘ e,T ∘ e,fun s => ⟨h₁ _,h₂ _,hT _⟩,?_,hf⟩
  intro s t hst
  have hw := Nat.mul_le_mul_right (k+1) (show (e s).val+1 ≤ (e t).val from he hst)
  rw [Nat.succ_mul] at hw
  simp only [Function.comp_apply,F]
  omega

end STLC3
