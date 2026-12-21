/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RecordBound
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

open Scale
variable {K L M H J : R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {r t : R}

namespace Tape
variable {B : Tape ι κ R}


variable {M₀ : ι → R}


open OrderDual

def reverse (B : Tape ι κ R) : Tape ιᵒᵈ κ R where
  l := B.l ∘ ofDual
  E := B.E
  marked := B.marked
  T := B.T
  σ := B.σ
  ξ := B.ξ
  a i := B.a i ∘ ofDual
  A u v := B.A (ofDual v) (ofDual u)
  S u := -B.S (ofDual u)
  P := B.P ∘ ofDual
  Z i u := -B.Z i (ofDual u)
  Y i := B.Y i ∘ ofDual

omit [LinearOrder ι] [IsStrictOrderedRing R] in
lemma reverse_size (B : Tape ι κ R) : B.reverse.size = B.size ∘ ofDual := by
  ext
  simp [reverse,size]

lemma Regular.swap_shift (h : B.Regular) (huv : u ≤ v) (hs : Single B.l u v)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hk : 0 ≤ K) :
    B.T * (L + (K+B.ξ/B.speed u+J)/B.σ) ≲ₐ
      B.T * (L + (K+B.ξ/B.speed v+J)/B.σ) := by
  have hu := h.moving u
  have hv := h.moving v
  have hp := h.pos
  have hq := h.unit
  have hd : B.ξ/B.speed u ≲ₐ B.ξ/B.speed v := by
    refine Dominated.div ?_ hu.ne'
    have he := (h.stable _ _ huv hs).2.mul_left (B.ξ/B.speed v)
    rwa [div_mul_cancel₀ _ hv.ne'] at he
  have h₁ : K+B.ξ/B.speed u ≲ₐ K+B.ξ/B.speed v :=
    (Scale.first hk (by positivity)).add (hd.trans (Scale.last hk (by positivity)))
  have h₂ : K+B.ξ/B.speed u+J ≲ₐ K+B.ξ/B.speed v+J :=
    (h₁.trans (Scale.first (by positivity) hj)).add (Scale.last (by positivity) hj)
  apply Dominated.mul_left
  apply (Scale.first hl (by positivity)).add
  refine Dominated.trans ?_ (Scale.last hl (by positivity))
  simpa only [div_eq_mul_inv] using h₂.mul_right B.σ⁻¹

theorem Regular.reverse (h : B.Regular) : B.reverse.Regular := by
  refine ⟨h.letters.dual,?_,?_,h.active,h.pos,h.unit,h.upper,h.short,h.nn,
    fun _ => h.ref _,fun _ _ => h.bounded _ _,fun _ => h.moving _,fun _ => h.low _,
    fun _ => h.high _,fun _ _ h' => h.mass _ _ h',?_,?_,?_,?_,?_,?_,?_,
    fun _ => h.pivot _,?_,?_,?_,?_⟩
  · rw [reverse_size]
    intro x _ y _ hxy
    obtain ⟨p,hp,he⟩ := h.peaks (ofDual y) trivial (ofDual x) trivial hxy
    exact ⟨toDual p,⟨hp.2,hp.1⟩,fun z hz => he (ofDual z) ⟨hz.2,hz.1⟩⟩
  · intro x _ y _ hxy
    obtain ⟨p,hp,he⟩ := h.pmax (ofDual y) trivial (ofDual x) trivial hxy
    exact ⟨toDual p,⟨hp.2,hp.1⟩,fun z hz => he (ofDual z) ⟨hz.2,hz.1⟩⟩
  · intro _ _ _ _ ha hx hb
    exact h.mono _ _ _ _ hb hx ha
  · intro a x b h₁ h₂
    rw [add_comm]
    exact h.joint _ _ _ h₂ h₁
  · intro j a b x hx y hy
    exact h.spread j (ofDual b) (ofDual a) (ofDual x) ⟨hx.2,hx.1⟩ (ofDual y) ⟨hy.2,hy.1⟩
  · intro x y he hh
    exact (h.stable (ofDual y) (ofDual x) he ((single_dual (l := B.l) (u := ofDual y) (v := ofDual x) he).mp hh)).symm
  · intro x y he hh
    have ht : Single B.l (ofDual y) (ofDual x) := (single_dual (l := B.l) (u := ofDual y) (v := ofDual x) he).mp hh
    exact (h.travel _ _ he ht).trans (h.stable _ _ he ht).1
  · intro x y hs
    exact h.change (ofDual y) (ofDual x) (switch_dual.mp hs)
  · intro x y hs
    obtain ⟨h₁,h₂⟩ := h.order (ofDual y) (ofDual x) (switch_dual.mp hs)
    simp only [Tape.reverse,Function.comp_apply,neg_sub_neg,neg_lt_neg_iff]
    exact ⟨fun hg => ⟨(h₁ hg.symm).1,(h₁ hg.symm).2.2,(h₁ hg.symm).2.1⟩,
      fun hg hk => h₂ hk hg⟩
  · intro x
    simp [Tape.reverse,h.zero]
  · intro x
    change -B.Z _ _ - B.speed (ofDual x) * -B.S (ofDual x) ≲ₐ _
    rw [mul_neg,neg_sub_neg,← neg_sub]
    exact Dominated.neg_left.mpr (h.value _)
  · intro x y he H J hh hj hf hg
    rw [← neg_sub,Dominated.neg_left]
    exact h.integral (ofDual y) (ofDual x) he H J hh hj
      (fun z hz => by simpa only [reverse_size,Function.comp_apply,ofDual_toDual] using hf (toDual z) ⟨hz.2,hz.1⟩)
      (fun z hz => hg (toDual z) ⟨hz.2,hz.1⟩)
  intro x y he hs H J K hh hj hk hf hg hl
  have ht : Single B.l (ofDual y) (ofDual x) := (single_dual (l := B.l) (u := ofDual y) (v := ofDual x) he).mp hs
  change -B.S (ofDual y) - -B.S (ofDual x) ≲ₐ _
  rw [neg_sub_neg]
  exact (h.shift _ _ he ht H J K hh hj hk
    (fun z hz => by simpa only [reverse_size,Function.comp_apply,ofDual_toDual] using hf (toDual z) ⟨hz.2,hz.1⟩)
    (fun z hz => hg (toDual z) ⟨hz.2,hz.1⟩)
    (fun z hz => hl (toDual z) ⟨hz.2,hz.1⟩)).trans (h.swap_shift he ht hh hj hk)


def blockCount (k n m : ℕ) := 2^(needed k n m + needed k n m)

/-- The common threshold depends on the number of letters and the
two direction counts, independently of the constants in Regular. -/
theorem Estimates.limit [Fintype κ] (h : B.Estimates n m) (h' : B.reverse.Estimates n m)
    (hn : 0 < n) : ¬Blocks univ (blockCount (Fintype.card κ) n m) B.block := by
  rintro ⟨Y,_,hg⟩
  let j := needed (Fintype.card κ) n m
  let N := 2^(j+j)
  have hN : 0 < N := by unfold N; positivity
  have ht : N-1 < N := by omega
  have hb : Blocks (Icc (Y.a 0) (Y.b (N-1))) (2^(j+j)) (Contains B.l B.E) := by
    refine ⟨Y,?_,hg⟩
    intro i hi
    have hi' : i < N := hi
    have ha := Y.left (Nat.zero_le i) hi
    have hd := Y.right (i := i) (by omega) ht
    exact ⟨⟨ha,(Y.le _ hi).trans hd⟩,⟨ha.trans (Y.le _ hi),hd⟩⟩
  have hl := (Y.left (Nat.zero_le _) ht).trans (Y.le _ ht)
  rcases records (contains_extensions B.l B.E) h.regular.peaks (subset_univ _) hl
      (hg _ hN).1 (hg _ ht).2.1 hb with
    ⟨x,_,y,_,_,_,_,H⟩|⟨x,_,y,_,_,_,_,H⟩
  · exact h.record_limit hn H
  apply h'.record_limit (u := toDual y) (v := toDual x) hn
  rw [reverse_size]
  exact H.back_dual

end Tape
end IntervalChain
end STLC3
