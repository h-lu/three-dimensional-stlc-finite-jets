/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModestLetters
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

lemma Chained.entrance (hl : Chained l) (hx : u ≤ x) (hd : l u ≠ l x) :
    ∃ a ∈ Icc u x, ∃ b ∈ Icc u x, Switch l a b ∧ l b = l x ∧ Single l b x := by
  obtain ⟨a,ha,hn,hs⟩ := hl.last (D := {i | i ≠ l x}) hx hd
  obtain ⟨b,hb,he,ht⟩ := hl.first (D := {l x}) ha.2 (by simp)
  change l a ≠ l x at hn
  change l b = l x at he
  have hh := hb.1.lt_of_ne fun e => hn ((congrArg l e).trans he)
  refine ⟨a,ha,b,⟨ha.1.trans hb.1,hb.2⟩,
    ⟨hh,fun h => hn (h.trans he),?_⟩,he,?_⟩
  · intro y hay hyb
    exact hs y ⟨hay,hyb.le.trans hb.2⟩ (ht y ⟨hay.le,hyb⟩)
  intro y hy
  rw [he]
  exact not_not.mp (hs y ⟨hh.trans_le hy.1,hy.2⟩)

lemma Gap.inner (hg : Gap l D u v)
    (hn : l u ≠ l v ∨ (Ioo u v).Nonempty)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (he : x < y) (hs : Single l x y) :
    l x ∉ D := by
  intro h
  have ht (z : ι) (hz : z ∈ Icc x y) : l z ∈ D := (hs _ hz).symm ▸ h
  have hx' : x = u := by
    by_contra h'
    exact hg.2.2.2 _ ⟨hx.1.lt_of_ne (Ne.symm h'),he.trans_le hy.2⟩ h
  have hy' : y = v := by
    by_contra h'
    exact hg.2.2.2 _ ⟨hx.1.trans_lt he,hy.2.lt_of_ne h'⟩
      (ht y (right_mem_Icc.mpr he.le))
  subst x y
  rcases hn with h'|⟨z,hz⟩
  · exact h' (hs v (right_mem_Icc.mpr he.le)).symm
  exact hg.2.2.2 _ hz (ht _ (Ioo_subset_Icc_self hz))

namespace Tape
variable {B : Tape ι κ R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {H : R}

namespace Window
variable (W : B.Window a b D c Q₀)
include W

lemma entry (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hg : Gap B.l D u v)
    (hx : x ∈ Icc u v) (hd : B.l x ∉ D) :
    B.ξ/B.speed x ≪ₐ B.σ*Q₀ v := by
  have he : B.l u ≠ B.l x := fun e => hd (e ▸ hg.2.1)
  obtain ⟨r,hr,t,ht,hs,hl,h₁⟩ := W.reg.letters.entrance hx.1 he
  have xx := Icc_subset_Icc hu.1 hv.2 hx
  have h₂ (z : ι) (hz : z ∈ Icc u x) := W.size_le hv (x := z)
    ⟨hu.1.trans hz.1,hz.2.trans hx.2⟩
  have hh := W.reg.jump hs (Or.inr (hl.symm ▸ W.marked x xx hd))
    (h₂ _ hr) (h₂ _ ht)
  exact W.active_small xx hd (hh.2.trans
    ((sq_mono (W.reg.stable _ _ ht.2 h₁).1).mul_right _))

lemma light (hg : Gap B.l D u v) (hn : B.l u ≠ B.l v ∨ (Ioo u v).Nonempty)
    (hp : p ∈ Icc x y) (hq : q ∈ Icc x y) (hb : B.Retained D Q₀ p q)
    (hu : u ∈ Icc x y) (hv : v ∈ Icc x y) :
    B.A u v ≪ₐ B.A x y := by
  refine W.reg.letters _ _ hg.1.le (fun r s => B.A r s ≪ₐ B.A x y) ?_ ?_ ?_
  · intro r hr s hs hrs hh
    rcases hrs.eq_or_lt with e|e
    · subst s
      have h₁ := W.reg.joint r r r le_rfl le_rfl
      have h₀ : B.A r r = 0 := by linarith
      simp [h₀]
    have hd := hg.inner hn hr hs e hh
    exact (W.reg.travel _ _ hrs hh).trans
      (W.reg.outside hp hq (hb.2.2 _ hd) (Icc_subset_Icc hu.1 hv.2 hr))
  · intro r _ s _ h
    simp [W.reg.change _ _ h]
  intro r t s hrt hts he hf
  rw [W.reg.joint r t s hrt hts]
  exact he.add hf

lemma slow_change (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hg : Gap B.l D u v)
    (hm : B.Modest D Q₀ u v) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (he : x ≤ y) (hs : Single B.l x y) (hd : B.l x ∉ D) :
    B.S y-B.S x ≪ₐ Q₀ v := by
  let K := B.σ*Q₀ v
  have hn : 0 ≤ K := mul_nonneg W.reg.unit.le (W.posQ hv).le
  have hi (z) (hz : z ∈ Icc x y) := Icc_subset_Icc hx.1 hy.2 hz
  have hw (z) (hz : z ∈ Icc x y) := Icc_subset_Icc hu.1 hv.2 (hi z hz)
  have hl (z) (hz : z ∈ Icc x y) : Q₀ z ≲ₐ Q₀ v :=
    below (W.posQ (hw z hz)).le (W.inc (hw z hz) hv (hi z hz).2)
  have hh := W.reg.shift _ _ he hs (Q₀ v) K K (W.posQ hv).le hn hn
    (fun z hz => (below (abs_nonneg _) (W.sizeQ (hw z hz))).trans (hl z hz))
    (fun z hz => (W.price (hw z hz)).trans ((hl z hz).mul_left _))
    (fun z hz => (hm _ (hi z hz) (by rwa [hs _ hz])).trans ((hl z hz).mul_left _))
  apply hh.faint
  apply (W.reg.short.bounded _).trans
  apply (same _).add
  apply Dominated.div _ W.reg.unit.ne'
  rw [mul_comm (Q₀ v)]
  exact ((same K).add (W.entry hu hv hg hx hd).weak).add (same K)

end Window
end Tape
end IntervalChain
end STLC3
