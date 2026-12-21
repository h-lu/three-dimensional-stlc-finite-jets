/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClassifyIntervals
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


/-- The two values at a change of letter are distinct positions. -/
def Switch (l : ι → κ) (u v : ι) := u < v ∧ l u ≠ l v ∧ ∀ z, u < z → z < v → False

def Single (l : ι → κ) (u v : ι) := ∀ z ∈ Icc u v, l z = l u

def Gap (l : ι → κ) (D : Set κ) (u v : ι) :=
  u < v ∧ l u ∈ D ∧ l v ∈ D ∧ ∀ z ∈ Ioo u v, l z ∉ D

/-- Induction on the closed segments and switches of a finite word. -/
def Chained (l : ι → κ) := ∀ u v, u ≤ v → ∀ P : ι → ι → Prop,
  (∀ a ∈ Icc u v, ∀ b ∈ Icc u v, a ≤ b → Single l a b → P a b) →
  (∀ a ∈ Icc u v, ∀ b ∈ Icc u v, Switch l a b → P a b) →
  (∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c) → P u v

def Contains (l : ι → κ) (E : κ) (u v : ι) :=
  l u = E ∧ l v = E ∧ ∀ i, ∃ x ∈ Icc u v, ∃ y ∈ Icc u v, Switch l x y ∧ (l x = i ∨ l y = i)

lemma contains_extensions (l : ι → κ) (E : κ) :
    Extensions (Contains l E) (fun x => l x = E) := by
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩,?_⟩
  intro a u v b ha hb hu hv h
  refine ⟨ha,hb,fun i => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := h.2.2 i
  exact ⟨x,Icc_subset_Icc hu hv hx,y,Icc_subset_Icc hu hv hy,he⟩

lemma Contains.visit {E : κ} (h : Contains l E u v) (i : κ) :
    ∃ x ∈ Icc u v, l x = i := by
  obtain ⟨x,hx,y,hy,_,hi|hi⟩ := h.2.2 i
  · exact ⟨x,hx,hi⟩
  exact ⟨y,hy,hi⟩

open OrderDual

lemma single_dual (huv : u ≤ v) :
    Single (l ∘ ofDual) (toDual v) (toDual u) ↔ Single l u v := by
  constructor
  · intro h x hx
    exact (h (toDual x) ⟨hx.2,hx.1⟩).trans (h (toDual u) ⟨huv,le_rfl⟩).symm
  intro h x hx
  exact (h (ofDual x) ⟨hx.2,hx.1⟩).trans (h v (right_mem_Icc.mpr huv)).symm

lemma switch_dual :
    Switch (l ∘ ofDual) (toDual v) (toDual u) ↔ Switch l u v :=
  ⟨fun h => ⟨h.1,Ne.symm h.2.1,fun x a b => h.2.2 (toDual x) b a⟩,
    fun h => ⟨h.1,Ne.symm h.2.1,fun x a b => h.2.2 (ofDual x) b a⟩⟩

lemma Chained.dual (h : Chained l) : Chained (l ∘ ofDual) := by
  intro u v huv P h₁ h₂ h₃
  refine h (ofDual v) (ofDual u) huv (fun a b => P (toDual b) (toDual a)) ?_ ?_ ?_
  · intro a ha b hb hab hg
    exact h₁ _ ⟨hb.2,hb.1⟩ _ ⟨ha.2,ha.1⟩ hab ((single_dual hab).mpr hg)
  · intro a ha b hb hg
    exact h₂ _ ⟨hb.2,hb.1⟩ _ ⟨ha.2,ha.1⟩ (switch_dual.mpr hg)
  exact fun _ _ _ hp hq hr ht => h₃ _ _ _ hq hp ht hr

lemma Contains.dual {E : κ} (h : Contains l E u v) :
    Contains (l ∘ ofDual) E (toDual v) (toDual u) := by
  refine ⟨h.2.1,h.1,fun i => ?_⟩
  obtain ⟨a,ha,b,hb,hg,hi⟩ := h.2.2 i
  exact ⟨toDual b,⟨hb.2,hb.1⟩,toDual a,⟨ha.2,ha.1⟩,switch_dual.mpr hg,hi.symm⟩

lemma Chained.last (hl : Chained l) (huv : u ≤ v) (hu : l u ∈ D) :
    ∃ x ∈ Icc u v, l x ∈ D ∧ ∀ y ∈ Ioc x v, l y ∉ D := by
  let P (a b : ι) := (∃ x ∈ Icc a b, l x ∈ D ∧ ∀ y ∈ Ioc x b, l y ∉ D) ∨
    ∀ y ∈ Icc a b, l y ∉ D
  have hn (a b : ι) (hab : a ≤ b) (hb : l b ∈ D) : P a b :=
    Or.inl ⟨b,right_mem_Icc.mpr hab,hb,fun _ hy => absurd hy.1 hy.2.not_gt⟩
  have hh : P u v := by
    refine hl u v huv P ?_ ?_ ?_
    · intro a _ b _ hab h
      by_cases hb : l b ∈ D
      · exact hn a b hab hb
      right
      intro y hy
      rwa [(h _ hy).trans (h b (right_mem_Icc.mpr hab)).symm]
    · intro a _ b _ h
      by_cases hb : l b ∈ D
      · exact hn a b h.1.le hb
      by_cases ha : l a ∈ D
      · left
        refine ⟨a,left_mem_Icc.mpr h.1.le,ha,fun y hy => ?_⟩
        rw [hy.2.eq_of_not_lt (h.2.2 y hy.1)]
        exact hb
      right
      intro y hy
      rcases hy.1.eq_or_lt with rfl|h'
      · exact ha
      rwa [hy.2.eq_of_not_lt (h.2.2 y h')]
    intro a b c hab hbc h₁ h₂
    rcases h₂ with ⟨z,hz,hd,hh⟩|h₂
    · exact Or.inl ⟨z,⟨hab.trans hz.1,hz.2⟩,hd,hh⟩
    rcases h₁ with ⟨z,hz,hd,hh⟩|h₁
    · left
      refine ⟨z,⟨hz.1,hz.2.trans hbc⟩,hd,fun y hy => ?_⟩
      rcases le_total b y with h|h
      · exact h₂ _ ⟨h,hy.2⟩
      exact hh _ ⟨hy.1,h⟩
    right
    intro y hy
    rcases le_total b y with h|h
    · exact h₂ _ ⟨h,hy.2⟩
    exact h₁ _ ⟨hy.1,h⟩
  exact hh.resolve_right fun h => h _ (left_mem_Icc.mpr huv) hu

lemma Chained.first (hl : Chained l) (huv : u ≤ v) (hv : l v ∈ D) :
    ∃ x ∈ Icc u v, l x ∈ D ∧ ∀ y ∈ Ico u x, l y ∉ D := by
  obtain ⟨x,hx,hd,he⟩ := hl.dual.last (u := toDual v) (v := toDual u) (D := D) huv hv
  exact ⟨ofDual x,⟨hx.2,hx.1⟩,hd,fun y hy => he (toDual y) ⟨hy.2,hy.1⟩⟩


lemma Chained.surround (hl : Chained l) (hu : l u ∈ D) (hv : l v ∈ D)
    (hx : x ∈ Icc u v) (hd : l x ∉ D) :
    ∃ a ∈ Icc u v, ∃ b ∈ Icc u v, Gap l D a b ∧ x ∈ Ioo a b := by
  obtain ⟨a,ha,hd₁,h₁⟩ := hl.last hx.1 hu
  obtain ⟨b,hb,hd₂,h₂⟩ := hl.first hx.2 hv
  have hax : a < x := ha.2.lt_of_ne fun e => hd (e ▸ hd₁)
  have hxb : x < b := hb.1.lt_of_ne fun e => hd (e.symm ▸ hd₂)
  refine ⟨a,⟨ha.1,ha.2.trans hx.2⟩,b,⟨hx.1.trans hb.1,hb.2⟩,
    ⟨hax.trans hxb,hd₁,hd₂,?_⟩,hax,hxb⟩
  intro z hz
  rcases le_total z x with h|h
  · exact h₁ _ ⟨hz.1,h⟩
  exact h₂ _ ⟨h,hz.2⟩

lemma Chained.cross (hl : Chained l) (huv : u ≤ v)
    (hu : l u ∈ D) (hv : l v ∈ D) (U : Set κ) (ha : l u ∈ U) (hb : l v ∉ U) :
    ∃ a ∈ Icc u v, ∃ b ∈ Icc u v, Gap l D a b ∧ l a ∈ U ∧ l b ∉ U := by
  obtain ⟨a,ha,hda,h₁⟩ := hl.last (D := D ∩ U) huv ⟨hu,ha⟩
  obtain ⟨b,hb,hdb,h₂⟩ := hl.first (D := D \ U) ha.2 ⟨hv,hb⟩
  have hab := hb.1.lt_of_ne fun e => hdb.2 (e ▸ hda.2)
  refine ⟨a,ha,b,⟨ha.1.trans hb.1,hb.2⟩,⟨hab,hda.1,hdb.1,?_⟩,hda.2,hdb.2⟩
  intro z hz hd
  exact h₂ z ⟨hz.1.le,hz.2⟩ ⟨hd,fun h => h₁ z ⟨hz.1,hz.2.le.trans hb.2⟩ ⟨hd,h⟩⟩

lemma Blocks.dual (h : Blocks (Icc u v) n P) :
    Blocks (Icc (toDual v) (toDual u)) n (fun a b => P (ofDual b) (ofDual a)) := by
  obtain ⟨W,hw,h⟩ := h
  let Y : Series ιᵒᵈ n := {
    a := fun i => toDual (W.b (n-1-i))
    b := fun i => toDual (W.a (n-1-i))
    le := fun _ _ => W.le _ (by omega)
    gap := fun _ _ _ _ => W.gap _ _ (by omega) (by omega) }
  refine ⟨Y,?_,fun _ _ => h _ (by omega)⟩
  intro i hi
  obtain ⟨ha,hb⟩ := hw (n-1-i) (by omega)
  exact ⟨⟨hb.2,hb.1⟩,⟨ha.2,ha.1⟩⟩

lemma Blocks.back_dual {R : Type} [LinearOrder R] {f : ι → R} {E : κ}
    (h : Blocks (Icc u v) n (Back (Contains l E) f v)) :
    Blocks (Icc (toDual v) (toDual u)) n
      (Record (Contains (l ∘ ofDual) E) (f ∘ ofDual) (toDual v)) := by
  apply h.dual.mono Subset.rfl
  rintro a _ b _ _ ⟨he,x,hx,h⟩
  exact ⟨he.dual,toDual x,⟨hx.2,hx.1⟩,fun y hy => h (ofDual y) ⟨hy.2,hy.1⟩⟩

end IntervalChain
end STLC3
