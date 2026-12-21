/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

namespace Fast
variable (h : G.Fast e o) (p : G.Sizes o R S)
include h p

/-- If the longitudinal velocity in the chosen time unit is no larger
than the local radius, the crossing bound controls the scaled price. -/
lemma charge_from_area (i : Fin n) (hd : H ≲ₐ 1)
    (ho : H * AxisChoice.size (o (G.l i)) R ≲ₐ S)
    (hx : H * G.vx i 0 (G.l i) ≲ₐ G.x i 0) : H * G.charge ≲ₐ S := by
  by_contra hn
  have hs := smaller hn
  have hH : H ≠ 0 := fun he => hn (by rw [he,zero_mul]; exact no_size _)
  obtain ⟨δ,hδ,hz⟩ := h.height_bound p
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht : H * G.z i 0 ≪ₐ H * G.charge := by
    have h₁ := (hz i _ left_in).mul_left H
    rw [mul_add] at h₁
    exact h₁.take_faint ((hd.bounded _).faint hs)
      (by simpa only [Faint,abs_mul,abs_abs] using hδ.mul_left H)
  have hv : H * G.vy i 0 (G.l i) ≪ₐ H * G.charge :=
    weighted_three_small (h.velocity_bound p i left_in (h.order (G.l i)).components.1)
      (ho.faint hs) ((hd.unit_mul (p.lateral.upper i _ left_in)).faint hs) ht
  have hj : G.jy i 0 ≪ₐ H * G.charge :=
    ((h.column_upper i h₀ _).trans (p.lateral.upper i _ left_in)).faint hs
  have ha : H * G.sweep i 0 ≪ₐ G.x i 0 * (H * G.charge) := by
    rw [sweep_eq,mul_sub,mul_left_comm H,mul_left_comm H (G.jy i 0)]
    exact ((h.column_upper i h₀ G.F.X₁).mul_faint hv).sub
      (by rw [mul_comm (G.jy i 0)]; exact hx.mul_faint hj)
  have hc := (h.crossing i _ left_in).mul_left H
  rw [mul_left_comm] at hc
  exact ha.not_ge (mul_ne_zero (h.x_ne i left_in) (mul_ne_zero hH h.price.ne')) hc

lemma early_height (hd : H ≲ₐ 1) (hc : H*G.charge ≲ₐ S) (i : Fin n) (hu : Inside u) :
    H * G.z i u ≲ₐ S := by
  obtain ⟨δ,hδ,hz⟩ := h.height_bound p
  have he := (hz i _ hu).mul_left H
  rw [mul_add] at he
  exact he.take (hd.bounded _) ((hδ.weak.mul_left H).mul_abs.trans hc)

lemma transverse_paid (hd : H ≲ₐ 1) (hc : H*G.charge ≲ₐ S)
    (ho : H * AxisChoice.size (o b) R ≲ₐ S) (i : Fin n) (hu : Inside u)
    (ht : Vanishes G.F (G.Y b) L (o b)) (k : ℕ) :
    H * (R^k * G.fieldAt i u L (ad (G.Y e) (G.Y b) k)) ≲ₐ S :=
  weighted_three (h.transverse i hu ht (p.horizontal.upper _ _ hu) p.horizontal.small.weak k)
    ho (hd.unit_mul (p.lateral.upper _ _ hu)) (h.early_height p hd hc _ hu)

lemma width_travel (hc : ∀ i, G.duration i * G.charge ≪ₐ S)
    (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    G.y i u - G.y j v ≪ₐ S := by
  obtain ⟨δ,hδ,hz⟩ := h.height_bound p
  refine h.travel _ p.lateral.solid ?_ i j hu hv
  intro x w hw
  apply weighted_three_small (h.velocity_bound p x (fixed_inside hw) (h.order (G.l x)).components.1)
    (p.drift x) (((h.length x).bounded _).trans (p.lateral.upper _ _ (fixed_inside hw)))
  have he := (hz x _ (fixed_inside hw)).mul_left (G.duration x)
  rw [mul_add] at he
  exact he.take_faint ((h.length x).bounded _) ((hδ.weak.mul_left _).mul_abs.faint (hc x))

end Fast
end Transport.FlowWord

end STLC3
