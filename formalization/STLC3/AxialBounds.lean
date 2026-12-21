/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastAdjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Radius Tame.Preparation
variable {a b c d x y z : Value tiny}

lemma Dominated.divisor (h : x ≲ₐ y) (hz : z ≠ 0) : x/z ≲ₐ y/z :=
  Dominated.div (by rw [div_mul_cancel₀ _ hz]; exact h) hz

lemma Faint.divisor (h : x ≪ₐ y) (hz : z ≠ 0) : x/z ≪ₐ y/z :=
  Faint.div (by rw [div_mul_cancel₀ _ hz]; exact h) hz

lemma Dominated.ratio_bound (h : x ≲ₐ y) (hy : y ≠ 0) : x/y ≲ₐ 1 :=
  h.divisor hy |>.trans (by rw [div_self hy])

lemma Faint.ratio_small (h : x ≪ₐ y) (hy : y ≠ 0) : x/y ≪ₐ 1 :=
  h.divisor hy |>.trans (by rw [div_self hy])

lemma Dominated.divisor_swap (h : x ≲ₐ y) (hx : x ≠ 0) (hy : y ≠ 0) (z : Value tiny) :
    z/y ≲ₐ z/x := by
  apply Dominated.cancel _ hx
  rw [div_mul_cancel₀ _ hx,div_mul_eq_mul_div,mul_div_assoc]
  exact (same _).mul_bound (h.ratio_bound hy)

lemma Dominated.from_ratio (h : x/z ≲ₐ y) (hz : z ≠ 0) : x ≲ₐ y*z := by
  simpa only [div_mul_cancel₀ _ hz] using h.mul_right z

lemma Faint.from_ratio (h : x/z ≪ₐ y) (hz : z ≠ 0) : x ≪ₐ y*z := by
  simpa only [div_mul_cancel₀ _ hz] using h.mul_right z

lemma Dominated.into_ratio (h : x*z ≲ₐ y) (hz : z ≠ 0) : x ≲ₐ y/z :=
  Dominated.cancel (by rw [div_mul_cancel₀ _ hz]; exact h) hz

lemma Faint.into_ratio (h : x*z ≪ₐ y) (hz : z ≠ 0) : x ≪ₐ y/z :=
  Faint.cancel (by rw [div_mul_cancel₀ _ hz]; exact h) hz

end Scale

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

namespace Fast
variable (h : G.Fast e o) (p : G.Sizes o R S)
include h p

omit h in
lemma axial_solid : Solid (S/R) :=
  p.lateral.solid.trans (Dominated.into_ratio
    (by rw [mul_comm]; exact p.horizontal.small.weak.bounded S) p.horizontal.pos.ne')

lemma rate_paid (hc : ∀ i, G.duration i * G.charge ≪ₐ S)
    (i : Fin n) (hu : Inside u) (ht : Vanishes G.F (G.Y (G.l i)) L (o (G.l i))) :
    G.duration i * G.fieldAt i u L (ad (G.Y e) (G.Y (G.l i)) 1) ≪ₐ S/R := by
  obtain ⟨δ,hδ,hz⟩ := h.height_bound p
  have he := (hz i _ hu).mul_left (G.duration i)
  rw [mul_add] at he
  have ha := h.transverse i hu ht (p.horizontal.upper i _ hu) p.horizontal.small.weak 1
  rw [pow_one] at ha
  apply Faint.into_ratio _ p.horizontal.pos.ne'
  rw [mul_assoc,mul_comm _ R]
  exact weighted_three_small ha (p.drift i) ((h.length i).mul (p.lateral.upper i _ hu) |>.trans
    (by rw [one_mul]))
    (he.take_faint ((h.length i).bounded _) ((hδ.weak.mul_left _).mul_abs.faint (hc i)))

end Fast
end Transport.FlowWord

end STLC3
