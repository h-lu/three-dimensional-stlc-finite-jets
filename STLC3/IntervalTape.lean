/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LetterBound
public import STLC3.ArchCalc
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

/-- Data in the order of traversal. The mass counts the integral of a.
The functions Z and Y are levels one and two in count.tex. -/
structure Tape (ι κ R : Type) where
  l : ι → κ
  E : κ
  marked : Set κ
  T : R
  σ : R
  ξ : R
  a : κ → ι → R
  A : ι → ι → R
  S : ι → R
  P : ι → R
  Z : κ → ι → R
  Y : κ → ι → R

namespace Tape
variable {B : Tape ι κ R} {K H J : R}

def speed (B : Tape ι κ R) (x : ι) := B.a (B.l x) x
def size (B : Tape ι κ R) (x : ι) := |B.S x|
def block (B : Tape ι κ R) := Contains B.l B.E
def large (B : Tape ι κ R) (i : κ) (u v : ι) :=
  ∀ x ∈ Icc u v, ¬ B.a i x ≲ₐ B.A u v

/-- Common bounds on the whole time word, written independently of
the order of traversal when a sign change will take care of reversal. -/
structure Regular (B : Tape ι κ R) : Prop where
  letters : Chained B.l
  peaks : Peaks univ B.size
  pmax : Peaks univ (fun x => |B.P x|)
  active : B.marked.Nonempty
  pos : 0 < B.ξ
  unit : 0 < B.σ
  upper : B.σ ≤ 1
  short : B.T ≪ₐ 1
  nn : 0 ≤ B.T
  ref : ∀ x, B.a B.E x = 1
  bounded : ∀ i x, B.a i x ≲ₐ 1
  moving : ∀ x, 0 < B.speed x
  low : ∀ x, B.l x ∈ B.marked → B.speed x ≲ₐ B.σ
  high : ∀ x, B.l x ∉ B.marked → (1:R) ≲ₐ B.speed x
  mass : ∀ u v, u ≤ v → 0 ≤ B.A u v ∧ B.A u v ≲ₐ B.σ ∧ B.A u v ≪ₐ 1
  mono : ∀ a b x y, a ≤ x → x ≤ y → y ≤ b → B.A x y ≤ B.A a b
  joint : ∀ a x b, a ≤ x → x ≤ b → B.A a b = B.A a x + B.A x b
  spread : ∀ i a b, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    B.a i y-B.a i x ≲ₐ B.T*|B.a i x| + B.A a b
  stable : ∀ u v, u ≤ v → Single B.l u v → B.speed u ≲ₐ B.speed v ∧ B.speed v ≲ₐ B.speed u
  travel : ∀ u v, u ≤ v → Single B.l u v → B.A u v ≪ₐ B.speed u
  change : ∀ u v, Switch B.l u v → B.A u v = 0
  order : ∀ u v, Switch B.l u v →
    (B.l u ∈ B.marked ∨ B.l v ∈ B.marked →
      B.S v < B.S u ∧ B.ξ ≪ₐ B.speed u^2*(B.S u-B.S v) ∧
      B.ξ ≪ₐ B.speed v^2*(B.S u-B.S v)) ∧
    (B.l u ∉ B.marked → B.l v ∉ B.marked → max (B.S v-B.S u) 0 ≲ₐ B.ξ)
  pivot : ∀ x, B.l x = B.E → B.P x ≲ₐ B.ξ
  zero : ∀ x, B.Z B.E x = 0
  value : ∀ x, B.Z (B.l x) x - B.speed x * B.S x ≲ₐ |B.P x|+B.ξ
  integral : ∀ u v, u ≤ v → ∀ H J : R, 0 ≤ H → 0 ≤ J →
    (∀ x ∈ Icc u v, B.size x ≤ H) → (∀ x ∈ Icc u v, |B.P x| ≤ J) →
    B.P v - B.P u ≲ₐ B.A u v*H + B.T*(J+B.ξ)
  shift : ∀ u v, u ≤ v → Single B.l u v → ∀ H J K : R, 0 ≤ H → 0 ≤ J → 0 ≤ K →
    (∀ x ∈ Icc u v, B.size x ≲ₐ H) → (∀ x ∈ Icc u v, B.P x ≲ₐ J) →
    (∀ x ∈ Icc u v, B.Y (B.l x) x ≲ₐ K) →
    B.S v - B.S u ≲ₐ B.T * (H + (K + B.ξ/B.speed u + J)/B.σ)

namespace Regular
variable (h : B.Regular)
include h

lemma submass (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x ≤ y) :
    B.A x y ≲ₐ B.A u v :=
  below (h.mass _ _ hxy).1 (h.mono _ _ _ _ hx.1 hxy hy.2)

lemma split : Hereditary B.large := by
  intro i a b u v ha hb hl x hx hn
  have he := hx.1.trans hx.2
  exact hl x (Icc_subset_Icc ha hb hx)
    (hn.trans (below (h.mass _ _ he).1 (h.mono _ _ _ _ ha he hb)))

lemma outside {i : κ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v)
    (hi : ¬ B.large i a b) (hx : x ∈ Icc u v) :
    B.a i x ≲ₐ B.A u v := by
  unfold large at hi
  push Not at hi
  obtain ⟨p,hp,he⟩ := hi
  have ht := he.trans (h.submass ha hb (hp.1.trans hp.2))
  have hh := (h.spread i u v p (Icc_subset_Icc ha.1 hb.2 hp) x hx).take
    ((h.short.weak.bounded _).trans (Dominated.abs_left.mpr ht)) (same _)
  simpa only [sub_add_cancel] using hh.add ht

lemma flat {i : κ} (hi : B.large i u v) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    B.a i y - B.a i x ≪ₐ B.a i x :=
  (h.spread i u v x hx y hy).take_faint
    (Faint.abs_right.mp (h.short.bounded _)) (smaller (hi x hx))

lemma position (huv : u ≤ v) (hH : 0 ≤ H)
    (hs : ∀ x ∈ Icc u v, B.size x ≤ H) (hy : y ∈ Icc u v)
    (he : B.l y = B.E) (hx : x ∈ Icc u v) :
    B.P x ≲ₐ B.ξ + B.A u v*H := by
  obtain ⟨p,hp,hm⟩ := h.pmax u trivial v trivial huv
  let F := B.ξ + B.A u v*H
  have hn := mul_nonneg (h.mass u v huv).1 hH
  have hξ : B.ξ ≲ₐ F := first h.pos.le hn
  have hp' : B.P p ≲ₐ F := by
    have hd : B.P p-B.P y ≲ₐ B.A u v*H+B.T*(|B.P p|+B.ξ) := by
      have step (r t : ι) (hr : r ∈ Icc u v) (ht : t ∈ Icc u v) (hrt : r ≤ t) :
          B.P t-B.P r ≲ₐ B.A u v*H+B.T*(|B.P p|+B.ξ) := by
        have hw := Icc_subset_Icc hr.1 ht.2
        have hg := h.integral r t hrt H _ hH (abs_nonneg _)
          (fun z hz => hs z (hw hz)) (fun z hz => hm z (hw hz))
        exact hg.take (((h.submass hr ht hrt).mul_right H).trans
          (first hn (mul_nonneg h.nn (add_nonneg (abs_nonneg _) h.pos.le))))
          (last hn (mul_nonneg h.nn (add_nonneg (abs_nonneg _) h.pos.le)))
      rcases le_total y p with hy'|hy'
      · exact step _ _ hy hp hy'
      rw [← neg_sub,Dominated.neg_left]
      exact step _ _ hp hy hy'
    by_contra hno
    have hf := smaller hno
    have hg := hξ.faint hf
    have h₁ := (last h.pos.le hn).faint hf
    have h₂ := (h.short.bounded (|B.P p|+B.ξ)).trans
      ((Dominated.abs_left.mpr (same _)).add hg.weak)
    have hc := (hd.take_faint h₁ h₂).add ((h.pivot y he).faint hg)
    rw [sub_add_cancel] at hc
    exact unit_of_ne (fun e => hno (by simp [e])) hc
  exact (weak (hm x hx)).trans hp'

end Regular
end Tape
end IntervalChain
end STLC3
