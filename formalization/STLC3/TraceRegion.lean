/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StepSupport
public import STLC3.Residual
public import STLC3.Delete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {X : System m} {L : Axis} {p y w : State} {τ D R ε : ℝ}
    {u : Signal m} {z : ℝ → State}

open intervalIntegral in
theorem Trace.stays (h : X.Trace L R p y τ D ε u z w)
    (B : X.Region) (hs : ‖p‖ + (R*D+ε) + B.M*τ < B.r) :
    ∀ t ∈ Icc 0 τ, ‖z t-p‖ ≤ R*D+ε+B.M*τ ∧ ‖z t‖ ≤ B.r := by
  let f := fun r => X.velocity (u r) (z r)
  let g := fun t => ∫ r in (0:ℝ)..t, f r
  have hc : ContinuousOn g (Icc 0 τ) := by
    have hc := continuousOn_primitive_interval' h.int left_mem_uIcc
    rw [uIcc_of_le h.duration] at hc
    exact hc
  have hd (t) (ht : t ∈ Icc 0 τ) : ‖z t-p‖ ≤ R*D+ε+‖g t‖ :=
    (norm_le_norm_sub_add _ (g t)).trans (add_le_add_left (h.before t ht) _)
  let b := B.r - (‖p‖+(R*D+ε))
  have hb : B.M*τ < b := by unfold b; linarith
  have bound (t) (ht : t ∈ Icc 0 τ) (hb' : ‖g t‖ ≤ b) : ‖z t‖ ≤ B.r := by
    apply (norm_le_norm_sub_add _ p).trans
    unfold b at hb'
    linarith only [hd t ht,hb']
  have hi (s) (hs' : s ∈ Icc 0 τ) (hh : ∀ t ∈ Icc 0 s, ‖g t‖ ≤ b) :
      ‖g s‖ ≤ B.M*τ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
      (a := (0:ℝ)) (b := s) (C := B.M) ?_).trans ?_
    · intro t ht
      have hts : t ∈ Icc 0 s := by simpa [uIcc_of_le hs'.1] using uIoc_subset_uIcc ht
      have htτ := Icc_subset_Icc_right hs'.2 hts
      exact B.speed ((u.admissible τ).2 t htτ) (bound t htτ (hh t hts))
    rw [sub_zero,abs_of_nonneg hs'.1]
    exact mul_le_mul_of_nonneg_left hs'.2 B.Mpos.le
  have hstay : ∀ t ∈ Icc 0 τ, ‖g t‖ ≤ b := by
    by_contra! hx
    obtain ⟨t, ht, ht'⟩ := hx
    have h₀ := (mul_nonneg B.Mpos.le h.duration).trans hb.le
    obtain ⟨s,ht,he,hp⟩ := first_hit hc.norm (by simpa [g] using h₀)
      ⟨t,ht,ht'.le⟩
    exact (hi s ht hp).not_gt (he.symm ▸ hb)
  intro t ht
  exact ⟨(hd t ht).trans (add_le_add_right (hi t ht (fun s h =>
    hstay s (Icc_subset_Icc_right ht.2 h))) _),bound t ht (hstay t ht)⟩

end System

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

lemma Guard.velocity (h : Guard X F q R ε P) {v' : Input m} (hv : InCube v')
    (hp : ‖p‖ ≤ B.r) (hq : ‖q‖ ≤ B.r) (hd : ‖p-q‖ ≤ δ) :
    -ε - (‖F.Z‖+1)*B.K*δ ≤ P (X.velocity v' p) := by
  have hh := Frame.lower_of_vertices hv h.fields
  have hm := (B.lip hv hp hq).trans (mul_le_mul_of_nonneg_left hd B.Kpos.le)
  have hi := (axis_bound P hm).trans (mul_le_mul_of_nonneg_right h.bounded
    ((norm_nonneg _).trans hm))
  rw [map_sub] at hi
  linarith only [hh,(abs_le.mp hi).1]

theorem Guard.on_route (h : Guard X F q R (C*δ) P)
    (hx : X.Route F.Z R p w τ D 0)
    (hq : ‖q‖+δ < B.r) (hd : ‖p-q‖+R*D+B.M*τ ≤ δ) :
    -(C+(‖F.Z‖+1)*B.K)*δ*τ ≤ P (w-p) := by
  obtain ⟨u,z,v,hx⟩ := hx
  have hb := hx.stays B (by linarith only [hq,hd,norm_le_norm_sub_add p q])
  have hi : IntervalIntegrable (fun t => P (X.velocity (u t) (z t))) MeasureTheory.volume 0 τ :=
    ⟨P.integrable_comp hx.int.1,P.integrable_comp hx.int.2⟩
  have hl (t) (ht : t ∈ Icc 0 τ) :
      -(C*δ) - (‖F.Z‖+1)*B.K*δ ≤ P (X.velocity (u t) (z t)) := by
    obtain ⟨he,hr⟩ := hb t ht
    exact h.velocity ((u.admissible τ).2 t ht) hr
      (by linarith only [hq,hd,norm_nonneg (p-q),hx.budget,mul_nonneg B.Mpos.le hx.duration])
      ((norm_sub_le_norm_sub_add_norm_sub _ p _).trans (by linarith only [hd,he]))
  have hm := intervalIntegral.integral_mono_on hx.duration intervalIntegrable_const hi hl
  rw [P.intervalIntegral_comp_comm hx.int,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp hx.finish)
  have hp := h.increments v (hx.height.symm ▸ hx.mass) (by rw [hx.height]; exact hx.cone)
  rw [← he,defect,map_sub] at hp
  linarith only [hp,hm]

end Cut
end System
end STLC3
