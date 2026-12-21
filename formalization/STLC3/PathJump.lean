/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j β : ℚ} {ε η : ℝ}


variable {M N : Move} {i n k d : ℕ} {s δ μ α β' : ℝ}
variable {H : ContactSequence A}

variable {x' y' : State}

namespace Corridor
variable (h : A.Corridor M N f g a d t b δ)
include h

lemma increment (hx : A.NearEnd M f t b x ε) (hy : A.NearEnd N g t b y η)
    (hR : 0 ≤ R) (ha : a*‖A.frame.P‖*R ≤ 1/2) (he : 0 ≤ A.frame.Z (y-x))
    (hj : ‖y-x‖ ≤ R*A.frame.Z (y-x)) :
    ‖y-x‖ ≤ 2*R*A.frame.penaltyNorm a*(ε+η) := by
  have hg := h.transfer hx hy
  rw [Frame.gain,norm_sub_rev,← map_sub,← map_sub] at hg
  have hh := (A.frame.P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  have hl : A.frame.Z (y-x) ≤ 2*A.frame.penaltyNorm a*(ε+η) := by
    linarith only [hg,mul_le_mul_of_nonneg_right ha he,mul_le_mul_of_nonneg_left hh h.pos.le]
  exact hj.trans ((mul_le_mul_of_nonneg_left hl hR).trans_eq (by ring))

lemma change_start (hp : p ∈ Icc 0 b) (hx : M.upto (t,A.atRay p (g p),x)) :
    A.NearEnd M f t b x (2*A.frame.invNorm*|f p-g p|) := by
  obtain ⟨hu,hl⟩ := h.bounded p hp
  obtain ⟨u,hh,he⟩ := h.shiftM _ _ hl hx _ hu
  exact ⟨p,hp,u,hh,he.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (A.at_sub ..) (by norm_num))⟩

lemma change_target (hp : p ∈ Icc 0 b) (hx : N.upto (t,A.atRay p (f p),x)) :
    A.NearEnd N g t b x (2*A.frame.invNorm*|f p-g p|) := by
  obtain ⟨hu,hl⟩ := h.bounded p hp
  obtain ⟨u,hh,he⟩ := h.shiftN _ _ hu hx _ hl
  exact ⟨p,hp,u,hh,he.trans (by rw [mul_assoc,abs_sub_comm]; exact mul_le_mul_of_nonneg_left (A.at_sub ..) (by norm_num))⟩

lemma bridge (hp : p ∈ Icc 0 b) (hq : q ∈ Icc 0 b)
    (hu : w = f p ∧ z = f q ∨ w = g p ∧ z = g q)
    (hx : M.upto (t,A.atRay p w,x)) (hy : N.upto (t,A.atRay q z,y))
    (hR : 0 ≤ R) (ha : a*‖A.frame.P‖*R ≤ 1/2)
    (he : 0 ≤ A.frame.Z (y-x)) (hj : ‖y-x‖ ≤ R*A.frame.Z (y-x))
    (h₁ : |f p-g p| ≤ ε) (h₂ : |f q-g q| ≤ ε) :
    ‖y-x‖ ≤ 2*R*A.frame.penaltyNorm a*(2*A.frame.invNorm*ε) := by
  have hm := mul_nonneg (zero_le_two (α := ℝ)) A.frame.invNorm_nonneg
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hn : A.NearEnd M f t b x 0 := ⟨_,hp,x,hx,by simp⟩
    have hv := (h.change_target hq hy).enlarge (mul_le_mul_of_nonneg_left h₂ hm)
    simpa only [zero_add] using h.increment hn hv hR ha he hj
  have hn : A.NearEnd N g t b y 0 := ⟨_,hq,y,hy,by simp⟩
  have hv := (h.change_start hp hx).enlarge (mul_le_mul_of_nonneg_left h₁ hm)
  simpa only [add_zero] using h.increment hv hn hR ha he hj

end Corridor

end Study
end System
end STLC3
