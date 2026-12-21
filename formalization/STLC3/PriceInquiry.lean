/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisCharge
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

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}


structure Inquiry (S : Spot) (P₀ : Pattern C) (i j : Label m) (T a R : Value tiny) : Prop
    extends S.Charged P₀ i true T where
  lateral_mem : (j,false) ∈ P₀.roles
  profile : P₀.G S ≲ₐ R
  paid : T*S.x ≲ₐ R
  empty : a*S.x ≲ₐ R
  positive_fee : 0 < a
  test : S.Q C ≲ₐ R ∨ |S.Q C| ≤ 2*(a*C.l₀ j S)

end Spot
end FastSector
namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Inquiry
variable (h : S.Inquiry P₀ i j T a R) {l : Label m}
include h


lemma transverse_cost : S.x*S.Q C ≪ₐ R := by
  rcases h.test with hf|hf
  · exact (h.toBasic.small.bounded _).trans hf
  have hb : S.Q C ≲ₐ a*C.l₀ j S := (via hf).trans ((finite_scalar 2).bounded _)
  apply (hb.mul_left _).faint
  rw [mul_left_comm,← mul_assoc]
  exact h.empty.mul_small (h.unit h.valid h.lateral_mem)

lemma x_err : S.x*S.z ≪ₐ R := by
  have hp := h.weighted_p h.transverse_cost ((h.toBasic.small.bounded _).trans h.profile)
    (by rw [mul_left_comm,← mul_assoc]; exact h.paid.mul_small h.small_unit)
  apply h.toBasic.z_error _ ((h.budget.mul_right _).trans h.paid).swap
  rw [S.mass_eq C,mul_add]
  exact hp.mul_abs.add h.transverse_cost.mul_abs

lemma z_err' (hl : (l,true) ∈ P₀.roles) : C.d₀ l S*S.z ≪ₐ R :=
  ((h.valid.d_size hl S).1.mul_right _).faint h.x_err

lemma y_estimate (hl : (l,true) ∈ P₀.roles) :
    Slack |C.d₀ l S*S.vy (C.vector l)*S.py| (scalar tiny (C.weight l j)*(a*S.x)) R := by
  rcases h.test with hf|hf
  · have hp := h.h_minor h.valid hl hf (h.z_err' hl)
    have hn : 0 ≤ scalar tiny (C.weight l j) := scalar_le.mpr (C.weight_nn _ _)
    exact ⟨_,Faint.abs_left.mpr hp,le_add_of_nonneg_left (mul_nonneg hn
      (mul_pos h.positive_fee h.xp).le)⟩
  have ht := h.cross_size h.valid hl h.lateral_mem hf h.empty
  have hq := (((h.valid.d_size hl S).1.mul (S.q_size C).2).faint h.transverse_cost)
  exact Slack.abs_error (h.toBasic.vy_lead C h.valid.ready l hq (h.z_err' hl) ht)
    (h.coefficient h.valid hl h.lateral_mem hf)

lemma y_bound (hl : (l,true) ∈ P₀.roles) : C.d₀ l S*S.vy (C.vector l)*S.py ≲ₐ R :=
  Dominated.abs_left.mp ((h.y_estimate hl).weak (abs_nonneg _)
    ((scalar_size _ _).unit_mul h.empty) (same _))

lemma p_bound : S.P C ≲ₐ R := by
  by_contra hn
  have hu := smaller hn
  have hh := h.d_residual h.valid h.member (same _) (h.profile.trans hu.weak)
    ((h.y_bound h.member).faint hu) ((h.z_err' h.member).trans hu.weak)
  have ht := (h.valid.d_size h.member S).1.mul_left T
  rw [h.pay] at hh
  have hp : S.P C - (scalar tiny (P₀.A i)*P₀.G S + T*C.d₀ i S) ≪ₐ S.P C := by
    convert hh using 1
    ring
  exact hn (hp.reverse.close.2.trans (((scalar_size _ _).unit_mul h.profile).add (ht.trans h.paid)))

end Inquiry
end Spot
end FastSector

end STLC3
