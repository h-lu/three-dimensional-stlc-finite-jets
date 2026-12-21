/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReferencePayment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

variable {J : Individual C j}

namespace Charged
variable (h : S.Charged P j false M) (hj : J.Leads S)
include h hj

lemma value (hm : S.mass ≲ₐ R) (hf : J.amount S ≲ₐ R) (hl : M*C.l₀ j S ≲ₐ R) :
    S.Q C - (J.amount S + M*C.l₀ j S) ≪ₐ R := by
  have hz := h.z_err hm hl
  have hu := h.l_err h.valid h.member ((S.q_small C).trans hm) hz
  have hv := h.v_minor h.valid h.member ((S.p_small C).trans hm)
  have he := h.toBasic.pay_z C hz ((hj.amount h.toBasic).error.trans hf) hf
  have hx := h.pay
  rw [Spot.pay] at hx
  change C.l₀ j S*S.vz (C.vector j)*S.pz - J.amount S ≪ₐ R at he
  convert (hv.add hu).add he using 1
  linear_combination -C.l₀ j S * hx

lemma amount (hm : S.mass ≲ₐ R) (hl : M*C.l₀ j S ≲ₐ R) : J.amount S ≲ₐ R := by
  by_contra hn
  have ht := smaller hn
  have hu := h.value hj (hm.trans ht.weak) (same _) (hl.trans ht.weak)
  have he := hu.reverse.resume (((S.q_small C).trans hm).faint ht)
  have hh := he.sub (hl.faint ht)
  rw [add_sub_cancel_right] at hh
  exact unit_of_ne (x := J.amount S) (fun h₀ => hn (h₀.symm ▸ no_size _)) hh

lemma derivative (hm : S.mass ≲ₐ R) (hf : J.amount S ≲ₐ R) (hl : M*C.l₀ j S ≲ₐ R) :
    C.l₀ j S*(S.x*S.eval (grad (C.g j) eX))*S.pz -
      scalar tiny J.key.1*J.amount S ≪ₐ R := by
  have he := (h.toBasic.error_x (C.g_an j)).mul_left (C.l₀ j S)
  rw [mul_sub,mul_left_comm _ S.x S.z] at he
  have ht := he.faint (Faint.unit_mul h.toBasic.small.weak (h.z_err hm hl))
  have hd := ((hj.derivative h.toBasic).1.mul_left (C.l₀ j S)).trans hf
  rw [mul_sub,mul_left_comm _ (scalar tiny _)] at hd
  have hh := ht.step hd
  have hu := hh.mul_bound h.toBasic.unit.upper
  rw [sub_mul] at hu
  have hv := ((scalar_size _ (J.key.1:ℝ)).unit_mul hf).mul_small h.toBasic.unit.error
  rw [mul_sub,mul_one] at hv
  exact hu.step hv

end Charged
end Spot
end FastSector

end STLC3
