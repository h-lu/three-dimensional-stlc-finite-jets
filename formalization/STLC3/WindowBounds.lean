/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowSelection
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


namespace Window
variable (W : B.Window a b D c Q₀) {i₀ : κ}
include W


omit [IsStrictOrderedRing R] in
lemma posQ (hx : x ∈ Icc a b) : 0 < Q₀ x := (W.front x hx).1

omit [IsStrictOrderedRing R] in
lemma sizeQ (hx : x ∈ Icc a b) : B.size x ≤ Q₀ x := (W.front x hx).2

omit [IsStrictOrderedRing R] in
lemma size_le (hy : y ∈ Icc a b) (hx : x ∈ Icc a y) :
    B.size x ≤ Q₀ y := by
  have ht := Icc_subset_Icc (le_refl a) hy.2 hx
  exact (W.sizeQ ht).trans (W.inc ht hy hx.2)

lemma sigmaQ (hx : x ∈ Icc a b) : B.ξ ≪ₐ B.σ*Q₀ x :=
  (W.tiny x hx).trans (Dominated.mul_right (by
    rw [sq]
    exact (same _).mul_bound (below W.reg.unit.le W.reg.upper)) _)

lemma xi (hx : x ∈ Icc a b) : B.ξ ≪ₐ Q₀ x :=
  (W.sigmaQ hx).trans ((below W.reg.unit.le W.reg.upper).bounded _)

lemma smallQ (hi : i₀ ∈ D) (hx : x ∈ Icc a b) : B.ξ ≪ₐ c i₀*Q₀ x :=
  (W.tiny' _ hi x hx).trans (Dominated.mul_right (by
    rw [sq]
    exact (same _).mul_bound (W.upper _)) _)

lemma mixed (hi : i₀ ∈ D) (hx : x ∈ Icc a b) : B.ξ ≪ₐ B.σ*c i₀*Q₀ x := by
  rcases le_total B.σ (c i₀) with h|h
  · apply (W.tiny x hx).trans
    rw [sq]
    exact ((below W.reg.unit.le h).mul_left _).mul_right _
  apply (W.tiny' _ hi x hx).trans
  rw [sq]
  exact ((below (W.pos _).le h).mul_right _).mul_right _

lemma P_bound (hx : x ∈ Icc a b) :
    B.P x ≲ₐ B.ξ + B.A a b*Q₀ x := by
  have hh := W.reg.position hx.1 (W.posQ hx).le (fun _ => W.size_le hx)
    (left_mem_Icc.mpr hx.1) W.start (right_mem_Icc.mpr hx.1)
  have ha := W.reg.mass _ _ W.le
  have he := W.reg.submass (left_mem_Icc.mpr W.le) hx hx.1
  exact hh.take (first W.reg.pos.le (mul_nonneg ha.1 (W.posQ hx).le))
    ((he.mul_right _).trans (last W.reg.pos.le (mul_nonneg ha.1 (W.posQ hx).le)))

lemma price (hx : x ∈ Icc a b) : B.P x ≲ₐ B.σ*Q₀ x :=
  (W.P_bound hx).take (W.sigmaQ hx).weak ((W.reg.mass _ _ W.le).2.1.mul_right _)

lemma price_small (hi : i₀ ∈ D) (hx : x ∈ Icc a b) : B.P x ≪ₐ c i₀*Q₀ x :=
  (W.P_bound hx).take_faint (W.smallQ hi hx) ((W.small _ hi).mul_right _)

lemma seen (hx : x ∈ Icc a b) (hd : B.l x ∈ D) :
    B.Z (B.l x) x / c (B.l x) - B.S x ≪ₐ Q₀ x := by
  have hc := (W.pos (B.l x)).ne'
  have hh := (W.reg.value x).take_faint (Faint.abs_left.mpr (W.price_small hd hx))
    (W.smallQ hd hx)
  have hg := (W.flat _ hd x hx).mul (via (W.sizeQ hx))
  have he : B.Z (B.l x) x - B.S x*c (B.l x) ≪ₐ Q₀ x*c (B.l x) := by
    rw [mul_comm (Q₀ x)]
    convert hh.add hg using 1
    unfold speed
    ring
  simpa only [sub_div,mul_div_cancel_right₀ _ hc] using he.div hc

lemma active_small (hx : x ∈ Icc a b) (hd : B.l x ∉ D)
    (hz : B.ξ ≪ₐ B.speed x^2*Q₀ y) :
    B.ξ/B.speed x ≪ₐ B.σ*Q₀ y := by
  apply Faint.div _ (W.reg.moving x).ne'
  rw [sq,mul_assoc] at hz
  rw [mul_comm (B.σ*Q₀ y)]
  exact hz.trans (((W.reg.low x (W.marked x hx hd)).mul_right _).mul_left _)

end Window
end Tape
end IntervalChain
end STLC3
