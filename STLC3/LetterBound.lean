/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalLetters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

variable [Fintype κ]

/-- A cut argument gives the path length bound without extracting a
loop-free list of edges. -/
lemma cuts {p q : κ} (hd : 0 ≤ δ)
    (he : ∀ U : Set κ, p ∈ U → q ∉ U → ∃ i ∈ U, ∃ j ∉ U, w₀ j ≤ w₀ i + δ) :
    w₀ q ≤ w₀ p + (Fintype.card κ : R)*δ := by
  classical
  let S (k : ℕ) := Finset.univ.filter (fun i => w₀ i ≤ w₀ p + (k:R)*δ)
  have hmem (i : κ) (k : ℕ) : i ∈ S k ↔ w₀ i ≤ w₀ p + (k:R)*δ := by simp [S]
  have hh (k : ℕ) : w₀ p + (k:R)*δ < w₀ q → k+1 ≤ (S k).card := by
    induction k with
    | zero =>
      intro _
      exact Finset.card_pos.mpr ⟨p,(hmem _ _).mpr (by simp)⟩
    | succ k ih =>
      intro h
      have ht : w₀ p + (k:R)*δ + δ = w₀ p + ((k+1:ℕ):R)*δ := by push_cast; ring
      have hm := (le_add_of_nonneg_right hd).trans_eq ht
      have hk := hm.trans_lt h
      obtain ⟨i,hi,j,hj,hw⟩ := he (↑(S k)) ((hmem _ _).mpr
        (le_add_of_nonneg_right (by positivity))) (fun hq => hk.not_ge ((hmem _ _).mp hq))
      have hg : S k ⊂ S (k+1) := by
        refine ⟨fun z hz => (hmem _ _).mpr (((hmem _ _).mp hz).trans hm),?_⟩
        intro hs
        exact hj (hs ((hmem _ _).mpr
          (hw.trans ((add_le_add_left ((hmem _ _).mp hi) δ).trans_eq ht))))
      exact Nat.succ_le_of_lt ((ih hk).trans_lt (Finset.card_lt_card hg))
  by_contra! h
  exact (Nat.not_succ_le_self _) ((hh _ h).trans (Finset.card_le_univ _))

lemma Chained.bound (hl : Chained l) (huv : u ≤ v)
    (hu : l u ∈ D) (hv : l v ∈ D) (hd : 0 ≤ δ)
    (h : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, Gap l D a b → w₀ (l b) ≤ w₀ (l a)+δ) :
    w₀ (l v) ≤ w₀ (l u)+(Fintype.card κ : R)*δ := by
  refine cuts hd ?_
  intro U ha hb
  obtain ⟨a,ha,b,hb,hg,h₁,h₂⟩ := hl.cross huv hu hv U ha hb
  exact ⟨l a,h₁,l b,h₂,h a ha b hb hg⟩

theorem Contains.bound (h : Contains l E u v) (hl : Chained l)
    (hE : E ∈ D) (hw : w₀ E = 0) (hd : 0 ≤ δ)
    (he : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, Gap l D a b → w₀ (l b) ≤ w₀ (l a)+δ)
    (i : κ) (hi : i ∈ D) : |w₀ i| ≤ (Fintype.card κ : R)*δ := by
  obtain ⟨z,hz,rfl⟩ := h.visit i
  have ha := hl.bound hz.1 (D := D) (by rwa [h.1]) hi hd
    (fun a ha b hb => he a ⟨ha.1,ha.2.trans hz.2⟩ b ⟨hb.1,hb.2.trans hz.2⟩)
  have hb := hl.bound hz.2 hi (by rwa [h.2.1]) hd
    (fun a ha b hb => he a ⟨hz.1.trans ha.1,ha.2⟩ b ⟨hz.1.trans hb.1,hb.2⟩)
  rw [h.1,hw] at ha
  rw [h.2.1,hw] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end IntervalChain
end STLC3
