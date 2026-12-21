/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalSeries
public import STLC3.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z e : E} {r t δ ε η ρ κ : ℝ}

variable {ι : Type} [LinearOrder ι] {s : Set ι} {u v a b : ι}
    {Q : ι → ℝ} {Y : ι → E} {n : ℕ}

def Visible (Y : ι → E) (Q : ι → ℝ) (ε : ℝ) (x : ι) :=
  Y x ≠ 0 ∧ ε*Q x ≤ ‖Y x‖

def Close (Y : ι → E) (Q : ι → ℝ) (δ ε : ℝ) (u v : ι) :=
  ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y → Visible Y Q ε x → Visible Y Q ε y →
    ‖unit (Y y)-unit (Y x)‖ < δ

def Quasi (Y : ι → E) (Q : ι → ℝ) (ε : ℝ) (u v : ι) :=
  (∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y → ‖Y x‖ ≤ 2*‖Y y‖+ε*Q y) ∨
  (∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y → ‖Y y‖ ≤ 2*‖Y x‖+ε*Q y)

def Good (Y : ι → E) (Q : ι → ℝ) (δ ε : ℝ) (u v : ι) :=
  Close Y Q δ ε u v ∧ Quasi Y Q ε u v

lemma Close.distance (h : Close Y Q δ ε u v)
    (ha : a ∈ Icc u v) (hb : b ∈ Icc u v)
    (hx : Visible Y Q ε a) (hy : Visible Y Q ε b) :
    ‖unit (Y b)-unit (Y a)‖ < δ := by
  rcases le_total a b with e|e
  · exact h _ ha _ hb e hx hy
  rw [norm_sub_rev]
  exact h _ hb _ ha e hy hx

structure Directed (Y : ι → E) (Q : ι → ℝ) (s : Set ι) (e : E) (ε η : ℝ) : Prop where
  axis : ‖e‖ ≤ 1
  holds : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → ε*Q y ≤ ‖Y x‖+‖Y y‖ →
    Forward e η (Y x) (Y y)

lemma Directed.quasi (hh : Directed Y Q s e ε η) (hc : Close Y Q δ ε u v)
    (hε : 0 ≤ ε) (hq : MonotoneOn Q s) (h₀ : ∀ x ∈ s, 0 ≤ Q x)
    (hη : η ≤ 1/8) (hδ : δ ≤ 1/16) (hi : Icc u v ⊆ s) :
    Quasi Y Q ε u v := by
  by_contra hn
  unfold Quasi at hn
  push Not at hn
  obtain ⟨⟨a,ha,b,hb,hab,h⟩,⟨c,hd,d,he,hcd,h'⟩⟩ := hn
  have ha' := hi ha
  have hb' := hi hb
  have hc' := hi hd
  have hd' := hi he
  have hg := mul_nonneg hε (h₀ _ hb')
  have hk := mul_nonneg hε (h₀ _ hd')
  have hw := hq ha' hb' hab
  have hA : Visible Y Q ε a := ⟨norm_pos_iff.mp (by linarith [norm_nonneg (Y b)]),
    by linarith [norm_nonneg (Y b),mul_le_mul_of_nonneg_left hw hε]⟩
  have hD : Visible Y Q ε d := ⟨norm_pos_iff.mp (by linarith [norm_nonneg (Y c)]),
    by linarith [norm_nonneg (Y c)]⟩
  have hL := (hh.holds _ ha' _ hb' hab (by linarith [norm_nonneg (Y b)])).left hη (by linarith)
  have hR := (hh.holds _ hc' _ hd' hcd (by linarith [norm_nonneg (Y c)])).right hη (by linarith)
  have ht := hc.distance ha he hA hD
  linarith [(le_abs_self _).trans (point_gap hh.axis (Y a) (Y d))]

end IntervalChain
end STLC3
