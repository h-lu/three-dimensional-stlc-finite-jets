/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotSignals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

structure At (B : Slot) (z : Domain) : Prop where
  solves : (B.body z.1).Solves (B.vel z.1) z
  basis : (B.body z.1).Independent B.F (B.ref z.1) (B.weight z.1) z

lemma Regular.atPoint (h : B.Regular u) : ∀ᶠ s in tiny, B.At (path u s) :=
  (h.scaled.and h.basis).mono fun _ hs => ⟨hs.1,hs.2⟩

def rateAt (B : Slot) (z : Domain) :=
  logRate (B.body z.1).τ z (B.weight z.1)

namespace At
variable (h : B.At z)
include h

lemma nonzero : B.span z.1 ≠ 0 := h.solves.duration

lemma Z (k : ℕ) (hw : AnalyticAt ℝ (B.field W t z.1) ((B.body z.1).q z)) :
    HasDerivAt (fun v => B.Z W t k (z.1,v)) (B.span z.1 *
      (B.σ z.1^k*(B.point z).pair (B.played z)
        (jet (ad (B.ref z.1) (B.field W t z.1) (k+1)) ((B.body z.1).q z)))) z.2 := by
  have he := to_fraction (q := (B.body z.1).payment
    (ad (B.ref z.1) (B.field W t z.1) (k+1))) h.solves.duration
    (h.solves.pairing (ad_analytic h.basis.field hw (k+1)))
  rw [mul_left_comm]
  exact he.const_mul (B.σ z.1^k)

lemma S (ha : B.speed z ≠ 0) :
    HasDerivAt (fun v => B.S (z.1,v)) (B.span z.1 *
      (B.point z).dotS (B.played z) (hessian (B.ref z.1) ((B.body z.1).q z))
        (hessian (B.vel z.1) ((B.body z.1).q z)) (B.rateAt z)) z.2 :=
  to_fraction (q := fun y =>
    ((B.body z.1).based B.F (B.ref z.1) (B.weight z.1) y).S
      (jet (B.vel z.1) ((B.body z.1).q y))) h.solves.duration
    (h.solves.dotS h.basis.field (h.basis.near.mono fun _ he => he.valid)
      h.basis.first.differentiableAt h.basis.second.differentiableAt ha)

lemma P :
    HasDerivAt (fun v => B.P (z.1,v)) (B.span z.1 * (-B.Z B.V B.d 0 z)) z.2 := by
  have he := (h.basis.along h.solves).P_rate
  rw [time_zero] at he
  rw [Slot.Z,pow_zero,one_mul,ad_succ,ad_zero]
  exact to_fraction (q := fun y => ((B.body z.1).based B.F (B.ref z.1) (B.weight z.1) y).P)
    h.solves.duration he

lemma coefficient (hw : AnalyticAt ℝ (B.field W t z.1) ((B.body z.1).q z)) :
    HasDerivAt (fun v => B.coefficient W t (z.1,v))
      (B.span z.1 * (B.point z).dotA (B.played z) (B.reading W t z) (B.rateAt z)) z.2 := by
  have hd := h.solves.field_rate hw
  let Q := fun s => jet (B.field W t z.1)
    ((B.body z.1).q (axisTime z (B.body z.1).τ s))
  have he := (h.basis.along h.solves).frame.first_rate (Q := Q)
    (by simp only [Q,time_zero]; exact hd)
  dsimp only [Q] at he
  rw [time_zero] at he
  exact to_fraction (q := (B.body z.1).coefficient B.F (B.ref z.1) (B.field W t z.1)
    (B.weight z.1)) h.solves.duration he

end At
end Slot
end Transport
end STLC3
