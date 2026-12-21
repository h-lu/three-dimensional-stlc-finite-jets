/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileCapacity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

variable {L N P R : Move} {d d' η' : ℝ} {x' y' z p q : State} {Z : Axis}

/-- The actual endpoint differs from the reference endpoint by
a vertical deficit d up to an error at most εd. -/
def Hit (R : Move) (t : ℝ) (e : State) (ε m : ℝ) (x y : State) :=
  ∃ z : State, R (t,x,z) ∧ ∃ d : ℝ, 0 ≤ d ∧ m ≤ d ∧ ‖y-z-d • e‖ ≤ ε*d

lemma Hit.idle (h : R (t,x,x)) (ε : ℝ) (e : State) : Hit R t e ε 0 x x :=
  ⟨_,h,0,le_rfl,le_rfl,by simp⟩

lemma Hit.mono (h : Hit R t e ε m x y) (hs : ∀ z, R z → N z) (hm : d ≤ m)
    (he : ε ≤ η) : Hit N t e η d x y := by
  obtain ⟨z,hz,a,ha,ha',hb⟩ := h
  exact ⟨z,hs _ hz,a,ha,hm.trans ha',hb.trans (mul_le_mul_of_nonneg_right he ha)⟩

lemma Hit.replay (h : Hit R t e ε m x y) (hr : R.Bound X Z 0 C r)
    (ht : t ∈ Icc 0 r) (hx : ‖x‖ ≤ r) (hx' : ‖x'‖ ≤ r) (hd : 0 ≤ d)
    (hp : ‖x-x'-d • e‖ ≤ η*d) (hε : ε ≤ η) (hη : 0 ≤ η)
    (hs : C*t*(η+‖e‖) ≤ η) :
    ∃ y', R (t,x',y') ∧ ‖y'‖ ≤ ‖x'‖+C*t ∧ ∃ d', 0 ≤ d' ∧ m ≤ d' ∧
      ‖y-y'-(d+d') • e‖ ≤ (2*η)*(d+d') := by
  obtain ⟨z,hz,d',hd',hm,he⟩ := h
  obtain ⟨y',hy,hv⟩ := hr.change ht hx hz x' hx'
  refine ⟨y',hy,?_,d',hd',hm,?_⟩
  · linarith only [norm_le_norm_sub_add y' x',hr.dist ht hx' hy]
  have hh : ‖x'-x‖ ≤ (η+‖e‖)*d := by
    rw [norm_sub_rev]
    have h₁ := norm_le_norm_sub_add (x-x') (d • e)
    rw [norm_smul,Real.norm_of_nonneg hd] at h₁
    linarith only [h₁,hp]
  have h₂ : ‖(y'-z)-(x'-x)‖ ≤ η*d :=
    hv.trans ((mul_le_mul_of_nonneg_left hh (mul_nonneg hr.pos.le ht.1)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hd))
  rw [show y-y'-(d+d') • e = (y-z-d' • e)+(x-x'-d • e)-((y'-z)-(x'-x)) by
    rw [add_smul]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) h₂).trans ?_)
  linarith only [hp,he,mul_le_mul_of_nonneg_right hε hd',mul_nonneg hη hd']

end Comparison
end STLC3
