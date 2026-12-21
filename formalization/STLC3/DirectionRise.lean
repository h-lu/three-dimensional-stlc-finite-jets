/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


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

lemma small_pay (x : Place n (Value tiny)) (r : κ) :
    B.priceAt r x ≪ₐ B.lengthAt m A D x :=
  (h.late x r).faint ((h.root x.slot).2.1.bounded _)

lemma small_fare (x : Place n (Value tiny)) : B.fare D ≪ₐ B.lengthAt m A D x :=
  (fare_bound x (h.root x.slot).1).faint ((h.root x.slot).2.1.bounded _)

lemma first_ray (x : Place n (Value tiny)) (r : κ) :
    B.firstAt r x = scalar tiny (A r)*B.ray m A D x (.inl r)*B.lengthAt m A D x := by
  rw [ray_eq,h.high,mul_assoc,div_mul_cancel₀ _ (h.length_pos x).ne',
    mul_div_cancel₀ _ (scalar_pos.mpr (h.coefficients r)).ne']

lemma approx (he : i.val+1 = j.val) :
    B.bracket i j - scalar tiny (A (B.l i))*scalar tiny (A (B.l j))*
      (B.ray m A D (leave i) (.inl (B.l j)) - B.ray m A D (leave i) (.inl (B.l i)))*
      B.lengthAt m A D (leave i) ≪ₐ B.lengthAt m A D (leave i) := by
  have hh := (h.switch he).take_faint (Faint.abs_left.mpr (h.small_pay _ _)) (h.small_fare _)
  have h₁ := (h.values i 1 (right_mem_Icc.mpr zero_le_one)).mul (h.early (leave i) (B.l j))
  have h₂ := (h.values j 0 (left_mem_Icc.mpr zero_le_one)).mul (h.early (leave i) (B.l i))
  rw [one_mul] at h₁ h₂
  have ha := hh.add (h₁.sub h₂)
  rw [h.first_ray (leave i) (B.l j),h.first_ray (leave i) (B.l i)] at ha
  convert ha using 1
  ring

lemma rise (he : i.val+1 = j.val) (hg : max (B.bracket i j) 0 ≲ₐ B.fare D) :
    max (B.ray m A D (leave i) (.inl (B.l j)) - B.ray m A D (leave i) (.inl (B.l i))) 0 ≪ₐ 1 := by
  let a := scalar tiny (A (B.l i))
  let b := scalar tiny (A (B.l j))
  let u := B.ray m A D (leave i) (.inl (B.l i))
  let v := B.ray m A D (leave i) (.inl (B.l j))
  let p := B.bracket i j
  let R := B.lengthAt m A D (leave i)
  have hR : 0 < R := h.length_pos _
  have he' : p/R-a*b*(v-u) ≪ₐ 1 := by
    rw [show p/R-a*b*(v-u) = (p-a*b*(v-u)*R)/R from by
      rw [sub_div,mul_div_cancel_right₀ _ hR.ne']]
    exact Faint.div (by rw [one_mul]; exact h.approx he) hR.ne'
  have hp : max (p/R) 0 ≪ₐ 1 := by
    rw [show max (p/R) 0 = max p 0/R from by rw [← max_div_div_right hR.le,zero_div]]
    exact Faint.div (by rw [one_mul]; exact hg.faint (h.small_fare _)) hR.ne'
  have ht := abs_nonneg (p/R-a*b*(v-u))
  have hs := le_max_right (p/R) 0
  exact (weak_order (scalar_pos.mpr (h.coefficients (B.l i)))
    (scalar_pos.mpr (h.coefficients (B.l j)))
    (scalar_unit _ (h.coefficients _)) (scalar_unit _ (h.coefficients _))
    (Dominated.abs_left.mp (Scale.first ht hs)) (Scale.last ht hs)).faint
    ((Faint.abs_left.mpr he').add hp)

end Limits
end Portion
end Transport
end STLC3
