/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PathJump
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

/-- Either direction of travel is permitted. Only the endpoint of
the prescribed subword may move by μ. -/
def Subpath (M N : Move) (t : ℝ) (x y : State) (μ : ℝ) :=
  ∃ u, (M.upto (t,x,u) ∨ N.upto (t,x,u)) ∧ ‖u-y‖ ≤ μ

namespace Corridor
variable (h : A.Corridor M N f g a d t b δ)
include h

lemma gap_at (hp : p ∈ Ioc 0 b) (hy : A.Touch M N f g t b y η)
    (hx : ‖x‖ ≤ δ) (hh : Subpath M N t x y μ) :
    p^d ≤ 2*a*‖A.frame.P y-p • A.dir‖ + A.frame.penaltyNorm a*(η+2*‖x‖+μ) := by
  obtain ⟨u,hu,hu'⟩ := hh
  have hz : ‖(0:State)‖ ≤ δ := by simpa using h.size.le
  obtain ⟨hl,hr⟩ := h.sectionheight hy ⟨hp.1.le,hp.2⟩
  have hb (w : State) (hw : ‖w-u‖ ≤ 2*‖(0:State)-x‖) :
      ‖w-y‖ ≤ 2*‖x‖+μ := by
    rw [zero_sub,norm_neg] at hw
    exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans (add_le_add hw hu')
  rcases hu with hm|hn
  · obtain ⟨w,hw,hw'⟩ := h.shiftM _ _ hx hm 0 hz
    have he := h.left p hp w hw
    have hg := gain_stable (F := A.frame) h.pos.le (hb w hw') (y := A.atRay p (f p))
      (y' := A.atRay p (f p)) (η := 0) (by simp)
    rw [Frame.gain,Frame.gain,height,plane] at hg
    linarith only [hg,he,hr]
  obtain ⟨w,hw,hw'⟩ := h.shiftN _ _ hx hn 0 hz
  have he := h.right p hp w hw
  have hg := gain_stable (F := A.frame) h.pos.le (x := A.atRay p (g p)) (x' := A.atRay p (g p))
    (ε := 0) (by simp) (hb w hw')
  rw [Frame.gain,Frame.gain,height,plane,norm_sub_rev _ (A.frame.P y),
    norm_sub_rev _ (A.frame.P w)] at hg
  linarith only [hg,he,hl]

def avoidCost (F : Frame) (a : ℝ) :=
  2*a + F.penaltyNorm a*(2+2*F.invNorm*(1+a+F.penaltyNorm a))

lemma escape (hp : p ∈ Ioc 0 b) (hx : A.Touch M N f g t b x ε)
    (hy : A.Touch M N f g t b y ε) (hb : ‖x‖ ≤ δ)
    (hh : Subpath M N t x y ε) (hp' : ‖A.frame.P y-p • A.dir‖ ≤ ε)
    (hx' : ‖A.frame.P x‖ ≤ ε) : p^d ≤ avoidCost A.frame a*ε := by
  have hp₀ := h.pos
  have hi := h.state_bound hx
  have hx'' : ‖x‖ ≤ A.frame.invNorm*(1+a+A.frame.penaltyNorm a)*ε := by
    refine hi.trans ?_
    rw [mul_assoc A.frame.invNorm,add_mul (1+a) (A.frame.penaltyNorm a)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hx' (by positivity)) le_rfl) A.frame.invNorm_nonneg
  have ht := h.gap_at hp hy hb hh
  unfold avoidCost
  linarith only [ht,mul_le_mul_of_nonneg_left hp' hp₀.le,
    mul_le_mul_of_nonneg_left hx'' (A.frame.penaltyNorm_nonneg hp₀.le)]

/-- Appendix D, (awayzero). It suffices that the point of comparison
on the positive ray be known up to the stated tolerance. -/
theorem away_zero (hp : p ∈ Ioc 0 b) (hc : avoidCost A.frame a*p < 1)
    (hx : A.Touch M N f g t b x ε) (hy : A.Touch M N f g t b y ε)
    (hb : ‖x‖ ≤ δ) (hh : Subpath M N t x y ε)
    (hp' : ‖A.frame.P y-p • A.dir‖ ≤ ε) (he : ε ≤ p^(d+1)) :
    p^(d+1) < ‖A.frame.P x‖ := by
  by_contra! hz
  obtain ⟨w,hw,hw'⟩ := hh
  have hl := h.escape hp (hx.enlarge he) (hy.enlarge he) hb
    ⟨w,hw,hw'.trans he⟩ (hp'.trans he) hz
  rw [pow_succ] at hl
  linarith only [hl,mul_lt_mul_of_pos_right hc (pow_pos hp.1 d)]

end Corridor

end Study
end System
end STLC3
