/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Corridor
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

lemma gain_stable (ha : 0 ≤ a) (hx : ‖x'-x‖ ≤ ε) (hy : ‖y'-y‖ ≤ η) :
    F.gain a x y ≤ F.gain a x' y' + F.penaltyNorm a*(ε+η) := by
  have h := gain_diff (F := F) (x := x) (y := y) (x' := x') (y' := y')
    (j := 0) (k := 0) ha (map_zero _) (map_zero _)
  rw [map_zero,sub_zero,sub_zero,sub_zero] at h
  have hh := mul_le_mul_of_nonneg_left (add_le_add hx hy) (F.penaltyNorm_nonneg ha)
  unfold Frame.penaltyNorm at *
  linarith only [h,hh]

/-- Distance at most ε to a specified family of endpoints, with
an actual witness. In particular ε=0 means exact membership. -/
def NearEnd (A : Study) (M : Move) (f : ℝ → ℝ) (t b : ℝ) (x : State) (ε : ℝ) :=
  ∃ p ∈ Icc 0 b, ∃ x', M.upto (t,A.atRay p (f p),x') ∧ ‖x'-x‖ ≤ ε

def Touch (A : Study) (M N : Move) (f g : ℝ → ℝ) (t b : ℝ) (x : State) (ε : ℝ) :=
  A.NearEnd M f t b x ε ∧ A.NearEnd N g t b x ε

lemma NearEnd.shift (h : A.NearEnd M f t b x ε) (he : ‖x-y‖ ≤ η) :
    A.NearEnd M f t b y (ε+η) := by
  obtain ⟨p,hp,u,hu,hx⟩ := h
  exact ⟨p,hp,u,hu,(norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add hx he)⟩

lemma NearEnd.enlarge (h : A.NearEnd M f t b x ε) (he : ε ≤ η) :
    A.NearEnd M f t b x η := by
  obtain ⟨p,hp,u,hu,hx⟩ := h
  exact ⟨p,hp,u,hu,hx.trans he⟩

lemma NearEnd.nonneg (h : A.NearEnd M f t b x ε) : 0 ≤ ε := by
  obtain ⟨_,_,_,_,hx⟩ := h
  exact (norm_nonneg _).trans hx

lemma Touch.enlarge (h : A.Touch M N f g t b x ε) (he : ε ≤ η) :
    A.Touch M N f g t b x η := ⟨h.1.enlarge he,h.2.enlarge he⟩

namespace Corridor

variable (h : A.Corridor M N f g a d t b δ)

include h

lemma transfer (hx : A.NearEnd M f t b x ε) (hy : A.NearEnd N g t b y η) :
    A.frame.gain a x y ≤ A.frame.penaltyNorm a*(ε+η) := by
  obtain ⟨p,hp,u,hu,hx⟩ := hx
  obtain ⟨q,hq,v,hv,hy⟩ := hy
  exact (gain_stable h.pos.le hx hy).trans (add_le_of_nonpos_left (h.apart p hp q hq u v hu hv))

lemma exchange (hx : A.Touch M N f g t b x ε) (hy : A.Touch M N f g t b y η) :
    |A.frame.Z x-A.frame.Z y| ≤ a*‖A.frame.P x-A.frame.P y‖ + A.frame.penaltyNorm a*(ε+η) := by
  have h₁ := h.transfer hx.1 hy.2
  have h₂ := h.transfer hy.1 hx.2
  unfold Frame.gain at h₁ h₂
  rw [norm_sub_rev,add_comm η] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

lemma along (hp : p ∈ Icc 0 b) :
    A.NearEnd M f t b (A.atRay p (f p)) 0 ∧ A.NearEnd N g t b (A.atRay p (g p)) 0 :=
  ⟨⟨p,hp,_,(h.still _).1,by simp⟩,⟨p,hp,_,(h.still _).2,by simp⟩⟩

lemma pointheight (hx : A.Touch M N f g t b x ε) :
    |A.frame.Z x| ≤ a*‖A.frame.P x‖ + A.frame.penaltyNorm a*ε := by
  have hh := h.along (left_mem_Icc.mpr h.rad.le)
  rw [h.fzero,h.gzero,at_zero] at hh
  simpa using h.exchange hx hh

lemma sectionheight (hx : A.Touch M N f g t b x ε) (hp : p ∈ Icc 0 b) :
    let cost := a*‖A.frame.P x-p • A.dir‖ + A.frame.penaltyNorm a*ε
    g p-cost ≤ A.frame.Z x ∧ A.frame.Z x ≤ f p+cost := by
  obtain ⟨hu,hl⟩ := h.along hp
  have hh := h.transfer hx.1 hl
  have hh' := h.transfer hu hx.2
  rw [Frame.gain,height,plane,add_zero] at hh
  rw [Frame.gain,height,plane,norm_sub_rev,zero_add] at hh'
  exact ⟨by linarith only [hh],by linarith only [hh']⟩

lemma state_bound (hx : A.Touch M N f g t b x ε) :
    ‖x‖ ≤ A.frame.invNorm*((1+a)*‖A.frame.P x‖ + A.frame.penaltyNorm a*ε) := by
  have hb := A.frame.norm_point (A.frame.P x) (A.frame.Z x)
  rw [Frame.point_coord] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (by linarith only [h.pointheight hx]) A.frame.invNorm_nonneg)

lemma match_bound (hx : A.Touch M N f g t b x ε) (hy : A.Touch M N f g t b y η) :
    ‖x-y‖ ≤ A.frame.invNorm*((1+a)*‖A.frame.P x-A.frame.P y‖ +
      A.frame.penaltyNorm a*(ε+η)) := by
  apply (A.frame.coord_bound x y).trans
  exact mul_le_mul_of_nonneg_left (by linarith only [h.exchange hx hy]) A.frame.invNorm_nonneg

end Corridor

end Study
end System
end STLC3
