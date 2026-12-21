/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Division
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E × ℝ → ℝ}

lemma remainder (h : AnalyticAt ℝ G 0) :
    ∃ H : E × ℝ → ℝ, AnalyticAt ℝ H 0 ∧
      deriv (deriv (fun t => G (0,t))) 0 = 2 * H 0 ∧
      ∀ᶠ z in 𝓝 0, G z - G (z.1,0) - deriv (fun t => G (z.1,t)) 0 * z.2 = H z * z.2^2 := by
  obtain ⟨g,hg,he,hd⟩ := taylor h
  obtain ⟨H,hH,hq,hv⟩ := taylor hg
  have h₁ := hd.self_of_nhds.2
  rw [hv.self_of_nhds.1,smul_eq_mul] at h₁
  refine ⟨H,hH,h₁,?_⟩
  filter_upwards [he,hq,continuousAt_fst.tendsto.eventually hd] with z he hq hd
  rw [hd.1,he,smul_eq_mul]
  rw [smul_eq_mul] at hq
  rw [show g z = _ from sub_eq_iff_eq_add.mp hq]
  ring

theorem affine_error (h : AnalyticAt ℝ G 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 0, |G z - G (z.1,0)| ≤ C*|z.2| ∧
      |G z - G (z.1,0) - deriv (fun t => G (z.1,t)) 0 * z.2| ≤ C*z.2^2 := by
  obtain ⟨g,hg,he,_⟩ := taylor h
  obtain ⟨H,hH,_,hq⟩ := remainder h
  let C := max |g 0| |H 0| + 1
  have h₁ : |g 0| < C := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : |H 0| < C := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨C,(abs_nonneg _).trans_lt h₁,?_⟩
  filter_upwards [he,hq,hg.continuousAt.tendsto.abs.eventually_le_const h₁,
    hH.continuousAt.tendsto.abs.eventually_le_const h₂] with z he hq h₁ h₂
  rw [hq,he,smul_eq_mul,abs_mul,mul_comm,abs_mul,abs_of_nonneg (sq_nonneg z.2)]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (abs_nonneg _),mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)⟩

end Division

namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

lemma Flat.taylor (h : Flat f) : Taylor f := by
  obtain ⟨S⟩ := shape_exists h.curve h.ratio
  obtain ⟨H,hH,h₀,he⟩ := Division.remainder S.regular
  have hz : (fun t => S.G (0,t)) =ᶠ[𝓝 0] fun _ => 0 := S.zero
  rw [hz.deriv.deriv_eq] at h₀
  simp only [deriv_const'] at h₀
  have hH₀ : H 0 = 0 := by linarith
  intro g hg ε hε
  have ht : Tendsto (fun s => (s,g (s^S.d)/s^S.d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine Tendsto.prodMk_nhds (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds) ?_
    simpa [Function.comp_def,neg_div] using (hg.comp (powers S.pos)).neg
  have hb : Tendsto (fun z => |H z|) (𝓝 0) (𝓝 0) := by simpa [hH₀] using hH.continuousAt.tendsto.abs
  apply small_powers S.pos
  filter_upwards [self_mem_nhdsWithin,S.slope,ht.eventually S.eq,ht.eventually he,
    (hb.comp ht).eventually_le_const hε,(powers S.pos).eventually (crossing_smooth h.curve)]
    with s hs hf hz hh hm hd
  have hr := pow_pos (show 0 < s from hs) S.d
  let y := s^S.d
  have h₁ : f (y + g y) = y * S.G (s,g y/y) := by
    simpa [y,mul_add,mul_div_cancel₀ _ hr.ne'] using hz hs
  refine ⟨hd,?_⟩
  change y * |f (y + g y) - f y - deriv f y*g y| ≤ ε*(g y)^2
  have h₂ : y*(f (y + g y) - f y - deriv f y*g y) = H (s,g y/y)*(g y)^2 := by
    rw [h₁,hf.1,hf.2]
    change S.G (s,g y/y) - S.G (s,0) - _ * (g y/y) = H (s,g y/y)*(g y/y)^2 at hh
    rw [show S.G (s,g y/y) = _ from sub_eq_iff_eq_add.mp
      (sub_eq_iff_eq_add.mp hh)]
    change 0 < y at hr
    change y*(y*_ - y*S.G (s,0) - _ * g y) = _
    field_simp
    ring
  rw [← abs_of_pos (show 0 < y from hr),← abs_mul]
  simp only [abs_of_pos (show 0 < y from hr)]
  rw [h₂,abs_mul,abs_of_nonneg (sq_nonneg (g y))]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

end Cut
end System
end STLC3
