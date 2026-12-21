/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionTest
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

lemma tally {F : ℕ → ℝ} (hn : (4:ℝ) < n*κ)
    (hb : ∀ i < n, |F i| ≤ 1)
    (he : ∀ i, i+1 < n → F i + κ ≤ F (i+1)) (hk' : κ ≤ 1) :
    False := by
  have hu : 0 < n := Nat.pos_of_ne_zero fun h => by norm_num [h] at hn
  have hg (i : ℕ) (hi : i < n) : -1 + i*κ ≤ F i := by
    induction i with
    | zero => simpa using (abs_le.mp (hb 0 hu)).1
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),he i hi]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  subst n
  rw [Nat.cast_succ] at hn
  linarith [hg i (by omega),(abs_le.mp (hb i (by omega))).2]

def margin (δ : ℝ) := min (1/8) (min (δ^2/8) ((δ^2/32)^2/8))

lemma margin_pos (hd : 0 < δ) : 0 < margin δ := by unfold margin; positivity

lemma Directed.advance (h : Directed Y Q s e ε (margin δ))
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b)
    (hx : Visible Y Q ε a) (hy : Visible Y Q ε b)
    (hd : 0 < δ) (hv : δ ≤ ‖unit (Y b)-unit (Y a)‖) :
    δ^2/16 ≤ point e (Y b) - point e (Y a) := by
  have hh := h.holds _ ha _ hb hab (hy.2.trans (le_add_of_nonneg_left (norm_nonneg _)))
  exact hh.rise hx.1 hy.1 hd ((min_le_right _ _).trans (min_le_left _ _)) hv

lemma Directed.retreat (h : Directed Y Q s e ε (margin δ))
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b)
    (hx : Visible Y Q ε a) (hy : Visible Y Q ε b) (hd : 0 < δ) :
    point e (Y a) - point e (Y b) ≤ δ^2/32 := by
  by_contra! hn
  have ht := (le_abs_self _).trans (point_gap h.axis (Y b) (Y a))
  rw [norm_sub_rev] at ht
  have hh := h.holds _ ha _ hb hab (hy.2.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have he := hh.rise hx.1 hy.1 (by positivity : 0 < δ^2/32)
    ((min_le_right _ _).trans (min_le_right _ _)) (hn.le.trans ht)
  linarith [sq_nonneg (δ^2/32),sq_nonneg δ]

theorem Directed.count (h : Directed Y Q s e ε (margin δ))
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hε : 0 ≤ ε)
    (hq : MonotoneOn Q s) (h₀ : ∀ x ∈ s, 0 ≤ Q x)
    (hs : OrdConnected s) (hn : (4:ℝ) < n*(δ^2/32)) :
    Hits s n (Good Y Q δ ε) := by
  intro W hw
  have : Nonempty ι := ⟨W.a 0⟩
  by_contra! hbad
  have hi (i) (h' : i < n) : Icc (W.a i) (W.b i) ⊆ s := hs.out (hw i h').1 (hw i h').2
  have hc : ∀ i < n, ¬ Close Y Q δ ε (W.a i) (W.b i) := by
    intro i h' hg
    exact hbad i h' ⟨hg,h.quasi hg hε hq h₀ (min_le_left _ _) hd' (hi _ h')⟩
  unfold Close at hc
  push Not at hc
  choose! x hx y hy he hx' hy' hdxy using hc
  apply tally (F := fun i => point e (Y (x i))) hn
  · exact fun i hi => point_le h.axis (hx' i hi).1
  · intro i hij
    have ha : i < n := by omega
    have hb := hi _ ha (hy i ha)
    have hv := h.advance (hi _ ha (hx i ha)) hb (he i ha) (hx' i ha) (hy' i ha) hd (hdxy i ha)
    have hg := (hy i ha).2.trans ((W.gap i (i+1) (by omega) hij).trans (hx (i+1) hij).1)
    have hj := h.retreat hb (hi _ hij (hx _ hij)) hg (hy' i ha) (hx' _ hij) hd
    linarith
  nlinarith

end IntervalChain
end STLC3
