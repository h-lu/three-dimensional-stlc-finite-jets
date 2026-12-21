/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

structure Lane (B : ℝ → ℝ) : Prop where
  known : one.known B
  inside : ∀ᶠ t in 𝓝[>] (0:ℝ), B t ∈ Icc 0 (2*t)

namespace Lane

lemma of_eligible (h : Position.Eligible (fun _ => 0) (fun t => 2*t) B) : Lane B :=
  ⟨h.1.known,h.2⟩

lemma of_test (h : Position.Test k (fun _ => 0) (fun t => 2*t) C B H) : Lane B :=
  ⟨h.pos,h.side.mono fun _ e => e.1⟩

lemma nonneg_speed (hf : FiniteGerm H) (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ H s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ speed H s := by
  rcases one.sign hf.known with h|h|h
  · filter_upwards [right_open h,h] with s hs ht
    have he : H =ᶠ[𝓝 s] fun _ => 0 := hs
    simp [speed,ht,radial,he.deriv_eq]
  · obtain ⟨s,hs,ht⟩ := (h.and hp).exists
    exact (hs.not_ge ht).elim
  obtain ⟨b,hb,ht⟩ := hf.log_derivative (h.mono fun _ he => he.ne')
  filter_upwards [h,ht.eventually (lt_mem_nhds (show -1 < b by linarith))] with s hs ht
  unfold speed
  linarith [(lt_div_iff₀ hs).mp ht]

def velocity (B : ℝ → ℝ) := speed (fun t => B t / t)

lemma norm (h : Lane B) : FiniteGerm (fun t => B t/t) := by
  apply FiniteGerm.of_bound (C := 2) (one.div h.known identity)
  filter_upwards [h.inside,self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  rw [abs_div,id_eq,abs_of_pos hp,abs_of_nonneg ht.1,div_le_iff₀ hp]; exact ht.2

lemma tendsto (h : Lane B) : Tendsto B (𝓝[>] 0) (𝓝 0) := by
  refine h.norm.height_limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_div_cancel₀ _ (ne_of_gt ht)

lemma finite (h : Lane B) : FiniteGerm (velocity B) := h.norm.speed_finite

lemma derivative (h : Lane B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt B (velocity B t) t ∧ 0 ≤ velocity B t := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), B t = height (fun t => B t/t) t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_div_cancel₀ _ (ne_of_gt ht)).symm
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ B t/t := by
    filter_upwards [h.inside,self_mem_nhdsWithin] with t ht hp
    exact div_nonneg ht.1 (le_of_lt hp)
  filter_upwards [right_open he,h.norm.velocity,nonneg_speed h.norm h₀] with t ht hd hv
  exact ⟨hd.congr_of_eventuallyEq ht,hv⟩

lemma mono (h : Lane B) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), MonotoneOn B (Ioc 0 T) ∧ ContinuousOn B (Ioc 0 T) := by
  filter_upwards [Motion.short_ioc h.derivative] with T ht
  have hc : ContinuousOn B (Ioc 0 T) :=
    fun _ he => (ht _ he).1.continuousAt.continuousWithinAt
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Ioc _ _) hc ?_ ?_,hc⟩
  · exact fun _ he => (ht _ (interior_subset he)).1.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hd,hp⟩ := ht x (interior_subset hx)
  exact hd.deriv.symm ▸ hp

lemma leave (h : Lane B) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ a ∈ Ioo 0 (B T), ∃ t ∈ Ioo 0 T, B t = a := by
  filter_upwards [h.mono,self_mem_nhdsWithin] with T hm ht a ha
  obtain ⟨r,hr,hh⟩ := ((h.tendsto.eventually (gt_mem_nhds ha.1)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < T from ht)))).exists
  have hs : Icc r T ⊆ Ioc 0 T := fun _ hh' => ⟨hh.1.trans_le hh'.1,hh'.2⟩
  obtain ⟨t,hh',he⟩ := intermediate_value_Icc hh.2.le (hm.2.mono hs) (show a ∈ Icc (B r) (B T)
    from ⟨hr.le,ha.2.le⟩)
  exact ⟨t,⟨(hs hh').1,hh'.2.lt_of_ne (by rintro rfl; exact ha.2.ne he.symm)⟩,he⟩

end Lane

end MonotoneChart
end STLC3
