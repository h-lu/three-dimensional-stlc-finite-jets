/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraceRegion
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

variable {γ c σ τ D : ℝ} {d : ℕ} {B : X.Region} {P : Axis}

variable {κ Δ α β μ l₀ ρ : ℝ}

def narrowCost (A : Study) := A.frame.invNorm * (‖A.dir‖+3)

structure ShortChord (A : Study) (r Δ α β γ : ℝ) (d : ℕ) (x z y t : ℝ) : Prop where
  source : x ∈ Ioc 0 r
  target : y ∈ Ioc 0 r
  near : ‖A.atRay x z - A.atRay r α‖ ≤ narrowCost A * r^(d+2)
  left : |z| ≤ 4*r
  right : |t| ≤ 4*r
  rise : |t-z| ≤ 2*(Δ*r)
  distance : |y-x| = Δ*r
  slope : |t-z-β*(y-x)| ≤ γ/2*r^d*(Δ*r)

lemma narrowCost_nonneg (A : Study) : 0 ≤ narrowCost A :=
  mul_nonneg A.frame.invNorm_nonneg (by positivity)

lemma narrow_bound (hx : |x-r| ≤ r^(d+2)) (hz : |z-α| ≤ 3*r^(d+2)) :
    ‖A.atRay x z - A.atRay r α‖ ≤ narrowCost A * r^(d+2) := by
  have h := A.frame.norm_point (A.frame.P (A.atRay x z - A.atRay r α))
    (A.frame.Z (A.atRay x z - A.atRay r α))
  rw [Frame.point_coord,map_sub,map_sub,Study.plane,Study.plane,Study.height,Study.height,
    ← sub_smul,norm_smul,Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [narrowCost,mul_assoc,add_mul,mul_comm ‖A.dir‖]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hz) A.frame.invNorm_nonneg

lemma short_chord (A : Study) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) (he : r ≤ γ/4)
    (ha : |α| ≤ r) (hb : |β| ≤ 1) (hf : |f r-α| ≤ r^(d+2))
    (hs : |β-deriv f r| ≤ r^d*r)
    (ht : ∀ u : ℝ, |u| ≤ 1*r^(d+2) → r*|f (r+u)-f r-deriv f r*u| ≤ u^2)
    (hd : 0 < Δ) (hd' : Δ ≤ r^(d+2)) :
    ShortChord A r Δ α β γ d ((1-Δ)*r) (f ((1-Δ)*r)) r (f r) ∧
    ShortChord A r Δ α β γ d r (f r) ((1-Δ)*r) (f ((1-Δ)*r)) := by
  let x := (1-Δ)*r
  have hp := hr.1
  have hle := hr.2.le
  have hh : r^(d+2) ≤ r^d*r := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_pos hp _).le hle).trans_eq (pow_succ _ _)
  have h₁ : r^d ≤ 1 := pow_le_one₀ hp.le hle
  have h₂ := hh.trans (mul_le_of_le_one_left hp.le h₁)
  have h₃ := hd'.trans h₂
  have h₄ : Δ*r ≤ r^(d+2) := (mul_le_of_le_one_right hd.le hle).trans hd'
  have h₆ := mul_pos hd hp
  have h₇ : x-r = -(Δ*r) := by unfold x; ring
  have hx : x ∈ Ioc 0 r := ⟨mul_pos (sub_pos.mpr (h₃.trans_lt hr.2)) hp,
    by linarith only [h₇,h₆]⟩
  have hxu : |x-r| = Δ*r := by rw [h₇,abs_neg,abs_of_pos h₆]
  have hxr : |r-x| = Δ*r := by rw [abs_sub_comm,hxu]
  have ht' := ht (x-r) (by rw [hxu,one_mul]; exact h₄)
  rw [add_sub_cancel,h₇,neg_sq] at ht'
  have ht'' : |f x-f r-deriv f r*(x-r)| ≤ Δ*(Δ*r) := by
    rw [h₇]
    apply le_of_mul_le_mul_left _ hp
    exact ht'.trans_eq (by ring)
  have hi : |(deriv f r-β)*(x-r)| ≤ r^d*r*(Δ*r) := by
    rw [abs_mul,abs_sub_comm (deriv f r),hxu]
    exact mul_le_mul_of_nonneg_right hs h₆.le
  have hh' : Δ+r^d*r ≤ γ/2*r^d := by
    linarith only [hd'.trans hh,mul_le_mul_of_nonneg_left he (pow_pos hp d).le]
  have hsl : |f x-f r-β*(x-r)| ≤ γ/2*r^d*(Δ*r) := by
    rw [show f x-f r-β*(x-r) = f x-f r-deriv f r*(x-r)+(deriv f r-β)*(x-r) by ring]
    exact (abs_add_le ..).trans ((add_le_add ht'' hi).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hh' h₆.le))
  have hsr : |f r-f x-β*(r-x)| ≤ γ/2*r^d*(Δ*r) := by
    rw [show f r-f x-β*(r-x) = -(f x-f r-β*(x-r)) by ring,abs_neg]; exact hsl
  have hl : |f x-f r| ≤ 2*(Δ*r) := by
    have hi := (abs_sub_le (f x-f r) (β*(x-r)) 0)
    rw [sub_zero,sub_zero,abs_mul,hxu] at hi
    have h₉ : γ/2*r^d ≤ 1 := (mul_le_of_le_one_right
      (half_pos hγ.1).le h₁).trans (by linarith only [hγ.2])
    linarith only [hi,hsl,mul_le_mul_of_nonneg_right h₉ h₆.le,
      mul_le_mul_of_nonneg_right hb h₆.le]
  have hf' := (abs_sub_le (f x) (f r) α).trans (add_le_add hl hf)
  have hf'' : |f x-α| ≤ 3*r^(d+2) := by linarith only [hf',h₄]
  have hm : |f r-α| ≤ 3*r^(d+2) := by linarith only [hf,abs_nonneg (f r-α)]
  have aux (z : ℝ) (hz : |z-α| ≤ 3*r^(d+2)) : |z| ≤ 4*r := by
    have hl := abs_sub_le z α 0
    rw [sub_zero,sub_zero] at hl
    linarith only [hl,ha,hz,h₂]
  have hrr : r ∈ Ioc 0 r := ⟨hp,le_rfl⟩
  exact ⟨⟨hx,hrr,narrow_bound (hxu.le.trans h₄) hf'',aux _ hf'',aux _ hm,
    by rw [abs_sub_comm]; exact hl,hxr,hsr⟩,
    ⟨hrr,hx,narrow_bound (by rw [sub_self,abs_zero]; positivity) hm,
      aux _ hm,aux _ hf'',hl,hxu,hsl⟩⟩

end Cut
end System
end STLC3
