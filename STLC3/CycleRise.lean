/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n k p q : ℕ} {i j a b : Fin n} {l : Fin n → κ} {r : κ}
    {P : Fin n → Fin n → Prop}

open Scale Place

variable [Fintype κ] {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w : κ → R} {δ : R}

lemma word_rise (hij : i ≤ j) (hd : 0 ≤ δ)
    (hs : ∀ x y : Fin n, i ≤ x → y ≤ j → x.val+1 = y.val → w (l y) ≤ w (l x)+δ) :
    w (l j) ≤ w (l i)+(Fintype.card κ:R)*δ := by
  apply cuts hd
  intro U hi hj
  by_contra hn
  have he (x y : Fin n) (hx : i ≤ x) (hy : y ≤ j) (h : x.val+1 = y.val) :
      l x ∈ U → l y ∈ U := by
    intro hg
    by_contra hh
    exact hn ⟨l x,hg,l y,hh,hs _ _ hx hy h⟩
  have hu := Place.pieces (enter_mono (R := R) hij)
    (fun a b => l a.slot ∈ U → l b.slot ∈ U)
    (fun _ _ _ _ _ e => by rw [e]; exact id)
    (fun _ ha _ hb h => he _ _ (Place.mono ha.1) (Place.mono hb.2) h.1)
    (fun _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁)
  exact hj (hu hi)

lemma Cycle.rise (hc : Cycle l r i j) (hr : w r = 0) (hd : 0 ≤ δ)
    (hs : ∀ x y : Fin n, i ≤ x → y ≤ j → x.val+1 = y.val → w (l y) ≤ w (l x)+δ)
    (t : κ) : |w t| ≤ (Fintype.card κ:R)*δ := by
  obtain ⟨u,hu,rfl⟩ := hc.2.2 t
  have h₁ := word_rise hu.1 hd (fun x y hx hy => hs x y hx (hy.trans hu.2.le))
  have h₂ := word_rise hu.2.le hd (fun x y hx hy => hs x y (hu.1.trans hx) hy)
  rw [hc.1,hr,zero_add] at h₁
  rw [hc.2.1,hr] at h₂
  exact abs_le.mpr ⟨by linarith,h₁⟩

end IntervalChain

namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable {M J : Value tiny} {δ : ℝ}

variable [Fintype κ] {q : κ ⊕ Option κ}

namespace Limits
variable (h : B.Limits m A D)
include h

lemma budge (hd : 0 < δ) (hc : B.Directed m A D δ i j)
    (hz : z ∈ Icc (enter i) (enter j))
    {a b : Fin n} (ha : i ≤ a) (hb : b ≤ j) (he : a.val+1 = b.val)
    (hg : max (B.bracket a b) 0 ≲ₐ B.fare D) :
    B.ray m A D z (.inl (B.l b)) ≤ B.ray m A D z (.inl (B.l a)) + 3*scalar tiny δ := by
  have hh := ((h.rise he hg).trans (scalar_unit _ hd)).lt (scalar_pos.mpr hd)
  have hx := leave_mem (a := a) (i := i) (j := j) ⟨ha,by omega⟩
  have h₁ := (abs_le.mp (h.close hc hz hx (.inl (B.l b)))).2
  have h₂ := (abs_le.mp (h.close hc hx hz (.inl (B.l a)))).2
  have h₃ := (le_max_left _ _).trans_lt ((le_abs_self _).trans_lt hh)
  linarith

lemma ray_start (z : Place n (Value tiny)) : B.ray m A D z (.inl B.E) = 0 := by
  rw [ray_eq,h.high,first_zero,zero_div,zero_div]

end Limits
end Portion
end Transport
end STLC3
