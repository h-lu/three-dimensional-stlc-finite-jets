/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalTape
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


/-- Q remembers all points, including both sides of a jump. -/
structure Running (f Q : ι → R) (u : ι) : Prop where
  bound : ∀ x, u ≤ x → ∀ y ∈ Icc u x, f y ≤ Q x
  hit : ∀ x, u ≤ x → ∃ y ∈ Icc u x, Q x = f y

omit [_root_.Field R] [IsStrictOrderedRing R] in
lemma running {f : ι → R} (h : Peaks univ f) (u : ι) :
    ∃ Q : ι → R, Running f Q u := by
  have he (x : ι) : ∃ y, u ≤ x → y ∈ Icc u x ∧ ∀ t ∈ Icc u x, f t ≤ f y := by
    by_cases hx : u ≤ x
    · obtain ⟨y,hy⟩ := h _ trivial _ trivial hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose y hy using he
  exact ⟨fun x => f (y x),fun x hx => (hy x hx).2,fun x hx => ⟨_,(hy x hx).1,rfl⟩⟩

omit [_root_.Field R] [IsStrictOrderedRing R] in
lemma Running.mono {f : ι → R} (h : Running f Q₀ u) (hx : u ≤ x) (hy : x ≤ y) :
    Q₀ x ≤ Q₀ y := by
  obtain ⟨t,ht,he⟩ := h.hit x hx
  exact he.trans_le (h.bound y (hx.trans hy) t ⟨ht.1,ht.2.trans hy⟩)

omit [_root_.Field R] [IsStrictOrderedRing R] in
lemma Running.extend {f : ι → R} (h : Running f Q₀ u) (hx : u ≤ x) (hy : x ≤ y)
    (hk : Q₀ x ≤ K) (hg : ∀ t ∈ Icc x y, f t ≤ K) : Q₀ y ≤ K := by
  obtain ⟨t,ht,he⟩ := h.hit y (hx.trans hy)
  rw [he]
  rcases le_total x t with h'|h'
  · exact hg _ ⟨h',ht.2⟩
  exact (h.bound x hx _ ⟨ht.1,h'⟩).trans hk

/-- A record interval after classification. D denotes the large letters. -/
def Retained (B : Tape ι κ R) (D : Set κ) (Q : ι → R) (a b : ι) :=
  B.block a b ∧ (∃ t ∈ Icc a b, B.size t = Q b) ∧
    ∀ i ∉ D, ¬ B.large i a b

structure Window (B : Tape ι κ R) (a b : ι) (D : Set κ) (c : κ → R) (Q : ι → R) : Prop where
  reg : B.Regular
  le : a ≤ b
  start : B.l a = B.E
  main : B.E ∈ D
  pos : ∀ i, 0 < c i
  upper : ∀ i, c i ≲ₐ 1
  small : ∀ i ∈ D, B.A a b ≪ₐ c i
  flat : ∀ i ∈ D, ∀ x ∈ Icc a b, B.a i x-c i ≪ₐ c i
  marked : ∀ x ∈ Icc a b, B.l x ∉ D → B.l x ∈ B.marked
  inc : MonotoneOn Q (Icc a b)
  front : ∀ x ∈ Icc a b, 0 < Q x ∧ B.size x ≤ Q x
  extend : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ K, Q x ≤ K →
    (∀ t ∈ Icc x y, B.size t ≤ K) → Q y ≤ K
  tiny : ∀ x ∈ Icc a b, B.ξ ≪ₐ B.σ^2*Q x
  tiny' : ∀ i ∈ D, ∀ x ∈ Icc a b, B.ξ ≪ₐ c i^2*Q x

lemma Regular.jump (h : B.Regular) (hs : Switch B.l x y) (hi : B.l x ∈ B.marked ∨
    B.l y ∈ B.marked) (hx : B.size x ≤ H) (hy : B.size y ≤ H) :
    B.ξ ≪ₐ B.speed x^2*H ∧ B.ξ ≪ₐ B.speed y^2*H := by
  obtain ⟨_,h₁,h₂⟩ := (h.order _ _ hs).1 hi
  have hh := (via hx).sub (via hy)
  exact ⟨h₁.trans (hh.mul_left _),h₂.trans (hh.mul_left _)⟩

lemma Regular.tiny_at (h : B.Regular) (hl : B.block u v)
    (hs : ∀ x ∈ Icc u v, B.size x ≤ H) {i : κ} (hi : i ∈ B.marked) :
    ∃ x ∈ Icc u v, B.l x = i ∧ B.ξ ≪ₐ B.speed x^2*H := by
  obtain ⟨x,hx,y,hy,ht,he|he⟩ := hl.2.2 i
  · exact ⟨x,hx,he,(h.jump ht (Or.inl (he.symm ▸ hi)) (hs _ hx) (hs _ hy)).1⟩
  exact ⟨y,hy,he,(h.jump ht (Or.inr (he.symm ▸ hi)) (hs _ hx) (hs _ hy)).2⟩

lemma Regular.tiny_unit (h : B.Regular) (hl : B.block u v)
    (hs : ∀ x ∈ Icc u v, B.size x ≤ H) :
    B.ξ ≪ₐ B.σ^2*H := by
  obtain ⟨i,hi⟩ := h.active
  obtain ⟨x,_,he,ht⟩ := h.tiny_at hl hs hi
  exact ht.trans ((sq_mono (h.low x (he.symm ▸ hi))).mul_right H)

lemma Regular.first_speed (h : B.Regular) (hl : B.block u v)
    (hs : ∀ x ∈ Icc u v, B.size x ≤ H) (i : κ) :
    ∃ x ∈ Icc u v, B.l x = i ∧ B.ξ ≪ₐ B.speed x^2*H := by
  by_cases hi : i ∈ B.marked
  · exact h.tiny_at hl hs hi
  obtain ⟨x,hx,he⟩ := hl.visit i
  exact ⟨x,hx,he,(h.tiny_unit hl hs).trans
    ((sq_mono ((below h.unit.le h.upper).trans (h.high x (he.symm ▸ hi)))).mul_right H)⟩

end Tape
end IntervalChain
end STLC3
