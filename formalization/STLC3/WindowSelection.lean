/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TapeWindow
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



lemma Regular.begin (h : B.Regular) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v)
    (ho : p ≤ u) (hg : Running B.size Q₀ p)
    (hl : B.block a b) (hd : ∀ i ∈ D, B.large i u v)
    (he : ∀ i ∉ D, ¬B.large i a b) :
    ∃ c, B.Window b v D c Q₀ := by
  have huv := ha.1.trans ha.2
  have hab : a ≤ b := by
    obtain ⟨_,ht,_⟩ := hl.visit B.E
    exact ht.1.trans ht.2
  have hpb := ho.trans hb.1
  have hs : ∀ x ∈ Icc a b, B.size x ≤ Q₀ b :=
    fun x hx => hg.bound _ hpb _ ⟨(ho.trans ha.1).trans hx.1,hx.2⟩
  choose f hf hf' ht using h.first_speed hl hs
  have hr := h.tiny_unit hl hs
  have hpo : 0 < Q₀ b := by
    have hk := hs a (left_mem_Icc.mpr hab)
    have hn := (abs_nonneg (B.S a)).trans hk
    exact hn.lt_of_ne fun e => h.pos.ne' (by
      rw [← e,mul_zero] at hr
      exact hr.weak.zero)
  have hf₀ (i) : f i ∈ Icc u v := Icc_subset_Icc ha.1 hb.2 (hf i)
  have hf₁ (i) : B.a i (f i) = B.speed (f i) := by rw [speed,hf']
  have h₀ := (h.mass _ _ huv).2.2
  have hm (x : ι) (hx : x ∈ Icc b v) := hg.mono hpb hx.1
  have hp (x : ι) (hx : x ∈ Icc b v) := below hpo.le (hm x hx)
  refine ⟨fun i => B.speed (f i),h,hb.2,hl.2.1,?_,fun i => h.moving _,?_,?_,?_,?_,
    fun x hx y _ hxy => hg.mono (hpb.trans hx.1) hxy,?_,?_,
    fun x hx => hr.trans ((hp x hx).mul_left _),fun i _ x hx =>
      (ht i).trans ((hp x hx).mul_left _)⟩
  · by_contra hn
    have hm := h.outside ha hb (he B.E hn) ha
    rw [h.ref] at hm
    exact h₀.not_ge one_ne_zero hm
  · exact fun i => h.bounded _ _
  · intro i hi
    have hs := (h.submass hb (right_mem_Icc.mpr huv) hb.2).faint
      (smaller (hd i hi _ (hf₀ i)))
    rwa [hf₁] at hs
  · intro i hi x hx
    have hs := h.flat (hd i hi) (hf₀ i) (Icc_subset_Icc hb.1 (le_refl v) hx)
    rwa [hf₁] at hs
  · intro x hx hn
    by_contra hi
    have hh := h.outside ha hb (he _ hn) (Icc_subset_Icc hb.1 (le_refl v) hx)
    exact h₀.not_ge one_ne_zero ((h.high x hi).trans hh)
  · intro x hx
    have hpx := hpb.trans hx.1
    exact ⟨hpo.trans_le (hm x hx),hg.bound x hpx x (right_mem_Icc.mpr hpx)⟩
  exact fun x hx _ _ hxy _ hk hh => hg.extend (hpb.trans hx.1) hxy hk hh

/-- After discarding the first block all scale and price inequalities
are valid at once. The running maximum still begins at the original p. -/
theorem Regular.select [Fintype κ] (h : B.Regular)
    (hb : Blocks (Icc u v) ((m+1)^(2^Fintype.card κ)) (Record B.block B.size u)) :
    ∃ a b D c Q, B.Window a b D c Q ∧ Blocks (Icc a b) m (B.Retained D Q) := by
  classical
  obtain ⟨Q,hQ⟩ := running h.peaks u
  have hl := (contains_extensions B.l B.E).spans.record B.size u
  have hc := classify (u := u) (v := v) (Finset.univ : Finset κ).toList hl h.split
    (m := m+1) (by omega) (by simpa [block] using hb)
  obtain ⟨p,hp,q,hq,hpq,V,hV,W,hw,hw'⟩ := hc
  let D := Vᶜ
  have hD : ∀ i ∈ D, B.large i p q := fun i hi => hV i (by simp) hi
  have h₀ := hw 0 (Nat.zero_lt_succ m)
  have h₁ := hw' 0 (Nat.zero_lt_succ m)
  obtain ⟨c,hwc⟩ := h.begin h₀.1 h₀.2 hp.1 hQ h₁.1.1 hD
    (fun i hi => h₁.2 i (not_not.mp hi))
  refine ⟨_,_,D,c,Q,hwc,W.portion 1 m (by omega),?_,?_⟩
  · intro i hi
    have ht := W.gap 0 (1+i) (by omega) (by omega)
    exact ⟨⟨ht,(hw _ (by omega)).1.2⟩,
      ⟨ht.trans (W.le _ (by omega)),(hw _ (by omega)).2.2⟩⟩
  intro i hi
  have hi' : 1+i < m+1 := by omega
  obtain ⟨⟨hg,t,ht,hm⟩,hs⟩ := hw' _ hi'
  have h₃ := hp.1.trans (hw _ hi').1.1
  have h₄ := hp.1.trans (hw _ hi').2.1
  obtain ⟨x,hx,he⟩ := hQ.hit _ h₄
  exact ⟨hg,⟨t,ht,(hQ.bound _ h₄ t ⟨h₃.trans ht.1,ht.2⟩).antisymm
    (he.trans_le (hm x hx))⟩,fun j hj => hs j (not_not.mp hj)⟩

end Tape
end IntervalChain
end STLC3
