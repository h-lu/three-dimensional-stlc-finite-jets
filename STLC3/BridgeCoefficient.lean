/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowVertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation
variable {x y z T M R : Value tiny} {a b c : ℝ} {m n k : ℕ} {f : ℝ → ℝ}

def AtScale (x T : Value tiny) (a : ℝ) := x - scalar tiny a * T ≪ₐ T

namespace AtScale
variable (h : AtScale x T a)
include h

lemma error : x-scalar tiny a*T ≪ₐ T := h
lemma bound : x ≲ₐ T := add_diff h.error.weak ((scalar_size _ _).bounded _)
lemma main (ha : a ≠ 0) : x ∼ₐ scalar tiny a*T := h.error.trans (scalar_factor ha T).2
lemma size (ha : a ≠ 0) : x ≍ₐ T := (h.main ha).size.trans (scalar_factor ha T)
lemma changed (he : y-x ≪ₐ T) : AtScale y T a := he.step h.error

lemma ne (ht : T ≠ 0) (he : T ≲ₐ x) : a ≠ 0 := by
  intro ha
  have hh := h.error
  rw [ha,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at hh
  exact hh.not_ge ht he

lemma pos (ht : 0 < T) (he : T ≲ₐ x) (hx : 0 < x) : 0 < a :=
  scalar_pos.mp (pos_of_mul_pos_left ((h.main (h.ne ht.ne' he)).symm.pos hx) ht.le)

lemma unique (g : AtScale x T b) (ht : T ≠ 0) : a = b := by
  by_contra hn
  have hu := (h.error.reverse.step g.error)
  rw [← sub_mul] at hu
  exact hu.not_ge ht ((scalar_factor (sub_ne_zero.mpr hn) T).2)

lemma add (g : AtScale y T b) : AtScale (x+y) T (a+b) := by
  change x+y-(scalar tiny a+scalar tiny b)*T ≪ₐ T
  rw [add_mul,add_sub_add_comm]
  exact h.error.add g.error

lemma sub (g : AtScale y T b) : AtScale (x-y) T (a-b) := by
  change x-y-(scalar tiny a-scalar tiny b)*T ≪ₐ T
  rw [sub_mul,sub_sub_sub_comm]
  exact h.error.sub g.error

lemma mul (g : AtScale y M b) : AtScale (x*y) (T*M) (a*b) := by
  have hu := (h.error.mul g.bound).add (((scalar_size _ a).bounded T).mul_faint g.error)
  change x*y-(scalar tiny a*scalar tiny b)*(T*M) ≪ₐ T*M
  convert hu using 1
  ring

lemma scale (b : ℝ) : AtScale (scalar tiny b*x) T (b*a) := by
  have he := Faint.unit_mul (scalar_size _ b) h.error
  rw [mul_sub,← mul_assoc] at he
  exact he

lemma slack (g : AtScale y T b) (ht : 0 ≤ T) (he : a ≤ b) : Slack x y T := by
  have hu := (h.sub g).error
  refine ⟨_,hu,?_⟩
  have hv : scalar tiny (a-b) ≤ 0 := scalar_le.mpr (sub_nonpos.mpr he)
  linarith [mul_nonpos_of_nonpos_of_nonneg hv ht]

omit h in
lemma from_limit (he : Tendsto f (tiny : Filter ℝ) (𝓝 a))
    (hu : x = T*along tiny f) : AtScale x T a := by
  have hh := (scalar_limit he).mul_right T
  rw [sub_mul,one_mul,mul_comm _ T,← hu] at hh
  exact hh

omit h in
lemma zero (hu : x ≪ₐ T) : AtScale x T 0 := by
  simpa only [AtScale,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] using! hu

end AtScale
end Scale

end STLC3
