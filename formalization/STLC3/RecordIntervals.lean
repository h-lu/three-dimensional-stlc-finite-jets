/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BlockIntervals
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

variable {R : Type} [LinearOrder R] {f : ι → R} {e : ι → Prop} {x y z : ι}


def Extensions (P : ι → ι → Prop) (e : ι → Prop) :=
  (∀ x y, P x y → e x ∧ e y) ∧
  ∀ u x y v, e u → e v → u ≤ x → y ≤ v → P x y → P u v

def Peaks (s : Set ι) (f : ι → R) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≤ b → ∃ p ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f p

def Record (P : ι → ι → Prop) (f : ι → R) (u a b : ι) :=
  P a b ∧ ∃ p ∈ Icc a b, ∀ x ∈ Icc u b, f x ≤ f p

def Back (P : ι → ι → Prop) (f : ι → R) (v a b : ι) :=
  P a b ∧ ∃ p ∈ Icc a b, ∀ x ∈ Icc a v, f x ≤ f p

def Streak (s : Set ι) (e : ι → Prop) (n : ℕ) (Q : ι → ι → ι → ι → Prop) :=
  ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ e a ∧ e b ∧ Blocks (Icc a b) n (Q a b)

lemma Streak.subset {D : ι → ι → ι → ι → Prop} {t : Set ι} (h : Streak s e n D)
    (hs : s ⊆ t) : Streak t e n D := by
  obtain ⟨a,ha,b,hb,h⟩ := h
  exact ⟨a,hs ha,b,hs hb,h⟩

lemma Streak.zero {D : ι → ι → ι → ι → Prop} (hx : x ∈ s) (he : e x) :
    Streak s e 0 D :=
  ⟨x,hx,x,hx,le_rfl,he,he,⟨fun _ => x,fun _ => x,by simp,by simp⟩,
    fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩

lemma Blocks.expand (h : Blocks (Icc u v) n P) (hn : 0 < n)
    (he : Extensions P e) (hu : e u) (hv : e v) : P u v := by
  obtain ⟨W,hw,h⟩ := h
  exact he.2 _ _ _ _ hu hv (hw 0 hn).1.1 (hw 0 hn).2.2 (h _ hn)

lemma Blocks.split (h : Blocks (Icc u w) (n+m) P) (hn : 0 < n)
    (he : Extensions P e) :
    ∃ v ∈ Icc u w, e v ∧ Blocks (Icc u v) n P ∧ Blocks (Icc v w) m P := by
  obtain ⟨W,hw,h⟩ := h
  have hi : n-1 < n+m := by omega
  refine ⟨W.b (n-1),(hw _ hi).2,(he.1 _ _ (h _ hi)).2,
    ⟨W.portion 0 n (by omega),?_,fun _ _ => h _ (by omega)⟩,
    W.portion n m le_rfl,?_,fun _ _ => h _ (by omega)⟩
  · intro i hi'
    have hx := W.right (i := 0+i) (by omega) hi
    exact ⟨⟨(hw _ (by omega)).1.1,(W.le _ (by omega)).trans hx⟩,
      ⟨(hw _ (by omega)).2.1,hx⟩⟩
  intro i hi'
  have hx := W.gap (n-1) (n+i) (by omega) (by omega)
  exact ⟨⟨hx,(hw _ (by omega)).1.2⟩,
    ⟨hx.trans (W.le _ (by omega)),(hw _ (by omega)).2.2⟩⟩

/-- Binary splitting gives records in one orientation. A chosen maximum
on the larger side is added as a whole interval, with its own end values. -/
theorem records (he : Extensions P e) (hs : Peaks s f)
    (huw : Icc u w ⊆ s) (hle : u ≤ w) (hu : e u) (hw : e w)
    (h : Blocks (Icc u w) (2^(n+m)) P) :
    Streak (Icc u w) e n (fun x _ => Record P f x) ∨
    Streak (Icc u w) e m (fun _ y => Back P f y) := by
  induction n generalizing m u w with
  | zero => exact Or.inl (Streak.zero (left_mem_Icc.mpr hle) hu)
  | succ n ih =>
    induction m generalizing u w with
    | zero => exact Or.inr (Streak.zero (left_mem_Icc.mpr hle) hu)
    | succ m im =>
      rw [show n+1+(m+1) = (n+1+m)+1 by omega,pow_succ,mul_two] at h
      have hn : 0 < 2^(n+1+m) := by positivity
      obtain ⟨v,hv,ev,hl,hr⟩ := h.split hn he
      have le₁ := Icc_subset_Icc (le_refl u) hv.2
      have le₂ := Icc_subset_Icc hv.1 (le_refl w)
      obtain ⟨p,hp,hm⟩ := hs u (huw (left_mem_Icc.mpr hle)) w
        (huw (right_mem_Icc.mpr hle)) hle
      rcases le_total p v with h₁|h₂
      · rcases im (le₂.trans huw) hv.2 ev hw hr with h'|⟨a,ha,b,hb,hab,ea,eb,h'⟩
        · exact Or.inl (h'.subset le₂)
        right
        refine ⟨u,left_mem_Icc.mpr hle,b,le₂ hb,hv.1.trans hb.1,hu,eb,
          h'.cons (hv.1.trans ha.1) hab ⟨?_,p,⟨hp.1,h₁.trans ha.1⟩,?_⟩⟩
        · exact he.2 _ _ _ _ hu ea le_rfl ha.1 (hl.expand hn he hu ev)
        exact fun x hx => hm x ⟨hx.1,hx.2.trans hb.2⟩
      rw [show n+1+m = n+(m+1) by omega] at hl
      rcases ih (m := m+1) (le₁.trans huw) hv.1 hu ev hl with
        ⟨a,ha,b,hb,hab,ea,eb,h'⟩|h'
      · left
        refine ⟨a,le₁ ha,w,right_mem_Icc.mpr hle,ha.2.trans hv.2,ea,hw,
          h'.snoc hab (hb.2.trans hv.2) ⟨?_,p,⟨hb.2.trans h₂,hp.2⟩,?_⟩⟩
        · exact he.2 _ _ _ _ eb hw hb.2 le_rfl (hr.expand hn he ev hw)
        exact fun x hx => hm x ⟨ha.1.trans hx.1,hx.2⟩
      exact Or.inr (h'.subset le₁)

end IntervalChain
end STLC3
