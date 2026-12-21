/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleField
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {I : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Atlas K I V} {f g m n u v : α → ℝ}

namespace Base

lemma transfer_le (K : Base l) {L : Filter α} [NeBot L] (hl : L ≤ l)
    (hf : K.known f) (hg : K.known g)
    (h : ∀ᶠ x in L, f x ≤ g x) : ∀ᶠ x in l, f x ≤ g x := by
  rcases K.dichotomy hf hg with he|he
  · exact he
  obtain ⟨x,hx,hx'⟩ := (h.and (he.filter_mono hl)).exists
  exact (hx.not_gt hx').elim

lemma either (K : Base l) (h : K.known m) (hp : ∀ᶠ x in l, 0 < m x) :
    (∃ a, Tendsto m l (𝓝 a)) ∨ Tendsto m l atTop := by
  by_cases hc : ∃ C, ∀ᶠ x in l, m x ≤ C
  · obtain ⟨C,hc⟩ := hc
    exact Or.inl (K.limit h (C := C) ((hp.and hc).mono fun _ hx => by
      rw [abs_of_pos hx.1]; exact hx.2))
  right
  apply Filter.tendsto_atTop.mpr
  intro C
  exact ((K.dichotomy h (K.const C)).resolve_left fun he => hc ⟨C,he⟩).mono fun _ hx => hx.le

def scale (A : Atlas K I V) : Scale A where
  monomial m := K.known m ∧ ∀ᶠ x in l, 0 < m x
  one := ⟨K.const _,Eventually.of_forall fun _ => one_pos⟩
  pos h := h.2
  mul h h' := ⟨K.mul h.1 h'.1,(h.2.and h'.2).mono fun _ he => mul_pos he.1 he.2⟩
  inv h := ⟨K.inv h.1,h.2.mono fun _ hx => inv_pos.mpr hx⟩
  root hd h := ⟨K.root hd h.1 h.2,h.2.mono fun _ hx => Real.rpow_pos_of_pos hx _⟩
  limit h := K.either h.1 h.2
  bounded h ht := A.scalar h.1 ht
  congr h he := ⟨K.congr h.1 he,(h.2.and he).mono fun _ hx => hx.1.trans_eq hx.2⟩

lemma factor (A : Atlas K I V) (hf : K.known f) : (scale A).Factor f := by
  rcases K.sign hf with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨_,_,⟨K.neg hf,h.mono fun _ hx => neg_pos.mpr hx⟩,
      A.const (-1:ℝ),⟨_,by norm_num,tendsto_const_nhds⟩,Eventually.of_forall fun _ => by simp⟩
  exact Scale.Factor.monomial ⟨hf,h⟩

variable {ι : Type} [Fintype ι] {a : ι → α → ℝ}

lemma dominant (K : Base l) [Nonempty ι] (ha : ∀ i, K.known (a i)) :
    ∃ j : ι, ∀ i, ∀ᶠ x in l, |a i x| ≤ |a j x| := by
  let := K.proper
  let U := Ultrafilter.of l
  have he : ∀ᶠ x in U, ∃ j, ∀ i, |a i x| ≤ |a j x| := by
    apply Eventually.of_forall
    intro x
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun i => |a i x|) Finset.univ_nonempty
    exact ⟨j,fun i => hj _ (Finset.mem_univ _)⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨j,fun i => K.transfer_le (Ultrafilter.of_le l) (K.abs (ha i)) (K.abs (ha j))
    (hj.mono fun _ h => h i)⟩

lemma normalize [Nonempty ι] (K : Base l) (ha : ∀ i, K.known (a i)) :
    (∀ᶠ x in l, ∀ i, a i x = 0) ∨
    ∃ (j : ι) (q : ι → ℝ), (∀ᶠ x in l, a j x ≠ 0) ∧ q j = 1 ∧
      Tendsto (fun x i => a i x / a j x) l (𝓝 q) := by
  let := K.proper
  obtain ⟨j,hj⟩ := K.dominant ha
  by_cases hz : ∀ᶠ x in l, a j x = 0
  · left
    filter_upwards [eventually_all.mpr hj,hz] with x hx he i
    simpa [he] using hx i
  have hn : ∀ᶠ x in l, a j x ≠ 0 := by
    rcases (K.sign (ha j)).resolve_left hz with h|h
    · exact h.mono fun _ hx => hx.ne
    exact h.mono fun _ hx => hx.ne'
  have he (i : ι) : ∀ᶠ x in l, |a i x / a j x| ≤ 1 := by
    filter_upwards [hj i,hn] with x hx he
    rwa [abs_div,div_le_one (abs_pos.mpr he)]
  choose q hq using fun i => K.limit (K.div (ha i) (ha j)) (he i)
  refine Or.inr ⟨j,q,hn,?_,tendsto_pi_nhds.mpr hq⟩
  exact tendsto_nhds_unique (hq j)
    (tendsto_const_nhds.congr' (hn.mono fun _ hx => (div_self hx).symm))

end Base
end Tame
end STLC3
