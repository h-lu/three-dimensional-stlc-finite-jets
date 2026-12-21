/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position


lemma log_rate_pos (ha : one.known A) (hc : Tendsto A (𝓝[>] 0) (𝓝[>] 0)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun s => radial A s / A s) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨d,hd,g,hg,hz,he⟩ := scalar_reparam ha (hc.mono_right nhdsWithin_le_nhds)
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s := by
    filter_upwards [he,(hc.comp (Param.pow_near hd)).eventually_mem self_mem_nhdsWithin] with s hs hh
    rwa [← hs]
  obtain ⟨j,a,ha',hj⟩ := Param.positive_lead hg hp
  have hn := hj.positive_degree ha'.ne' hz
  have hr := (hj.euler hn).quotient hj ha'.ne'
  have ht : Tendsto (fun s => radial g s / g s) (𝓝[>] 0) (𝓝 (j:ℝ)) := by
    simpa only [smul_eq_mul,← div_eq_inv_mul,mul_div_cancel_right₀ _ ha'.ne'] using! hr
  refine ⟨j/d,by positivity,?_⟩
  have hl : Tendsto (fun s => radial A (s^d) / A (s^d)) (𝓝[>] 0) (𝓝 ((j:ℝ)/d)) := by
    refine (ht.div_const (d:ℝ)).congr' ?_
    filter_upwards [chain_euler hd ha he,he] with s hs hh
    rw [hh,radial,smul_eq_mul,radial,smul_eq_mul,hs,div_right_comm]
  refine (hl.comp (root_near hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply,root_pow hd (le_of_lt hs)]

namespace Outer
variable (h : Outer k C A H)
include h

lemma pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < A t :=
  h.close.eventually_mem self_mem_nhdsWithin

lemma close₀ : Tendsto A (𝓝[>] 0) (𝓝 0) := h.close.mono_right nhdsWithin_le_nhds

lemma germ : FiniteGerm A := ⟨h.known,0,h.close₀⟩

lemma triple : Tendsto (fun t => (A t,t,Singular.height H t)) (𝓝[>] 0) (𝓝 0) :=
  h.close₀.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h.finite.height_limit)

lemma log_lower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), a*A t < radial A t := by
  obtain ⟨b,hb,he⟩ := log_rate_pos h.known h.close
  refine ⟨b/2,by positivity,?_⟩
  filter_upwards [h.pos,he.eventually_const_lt (half_lt_self hb)] with t ht hh
  exact (lt_div_iff₀ ht).mp hh

lemma first_small (hk : 0 < k) : Tendsto (fun t => t/A t) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h.small
  · filter_upwards [h.pos,self_mem_nhdsWithin] with t ht hp
    exact div_nonneg (le_of_lt hp) ht.le
  filter_upwards [h.close.eventually (Ioo_mem_nhdsGT one_pos),self_mem_nhdsWithin] with t ht hp
  exact div_le_div_of_nonneg_left (le_of_lt hp) (pow_pos ht.1 k)
    (by simpa using pow_le_pow_of_le_one ht.1.le ht.2.le hk)

lemma scale_bound (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖((A t,t,Singular.height H t):Space)‖ ≤ A t := by
  obtain ⟨x,hh⟩ := h.finite.finite
  have he := (h.first_small hk).mul hh
  rw [zero_mul] at he
  filter_upwards [h.pos,(h.first_small hk).eventually_le_const one_pos,
    he.abs.eventually_le_const (by simp : |(0:ℝ)| < 1),self_mem_nhdsWithin] with t hp ht hh hs
  rw [div_le_iff₀ hp,one_mul] at ht
  rw [div_mul_eq_mul_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul] at hh
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp,abs_of_pos (show 0 < t from hs)]
  exact max_le le_rfl (max_le ht hh)

end Outer
end Channel
end MonotoneChart
end STLC3
