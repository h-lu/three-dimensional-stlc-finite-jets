/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransversePair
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
variable {f : ℝ → ℝ}

/-- Analytical coordinates for the graph at relative horizontal offset u. -/
structure Shape (f : ℝ → ℝ) where
  d : ℕ
  pos : 0 < d
  G : ℝ × ℝ → ℝ
  regular : AnalyticAt ℝ G 0
  zero : ∀ᶠ u in 𝓝 0, G (0,u) = 0
  eq : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < z.1 →
    f (z.1^d*(1+z.2)) = z.1^d*G z

theorem shape_exists (hf : Puiseux f) (ht : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Nonempty (Shape f) := by
  obtain ⟨d,hd,H,hH,h₀,he⟩ := scalar_reparam
    (one.div hf.known regular.point.scalar) ht
  obtain ⟨R,hR,hp,hR'⟩ := root_germ hd (one_pos (α := ℝ))
  let U := fun z : ℝ × ℝ => 1 + z.2
  let B := fun z : ℝ × ℝ => z.1 * R (U z)
  have hu : AnalyticAt ℝ U 0 := analyticAt_const.fun_add (analytic_snd _)
  have hu₀ : U 0 = 1 := add_zero _
  have hr : AnalyticAt ℝ R (U 0) := hu₀.symm ▸ hR
  have hb : AnalyticAt ℝ B 0 := (analytic_fst _).fun_mul (hr.comp hu)
  have hb₀ : B 0 = 0 := zero_mul _
  have ha : AnalyticAt ℝ H (B 0) := hb₀.symm ▸ hH
  refine ⟨d,hd,fun z => U z * H (B z),hu.fun_mul (ha.comp hb),?_,?_⟩
  · simp [B,h₀]
  have hlu : Tendsto U (𝓝 0) (𝓝 1) := by simpa [hu₀] using hu.continuousAt.tendsto
  have hlb : Tendsto B (𝓝 0) (𝓝 0) := by simpa [hb₀] using hb.continuousAt.tendsto
  filter_upwards [hlu.eventually hR',hlu.eventually (hR.continuousAt.eventually_const_lt hp),
    hlb.eventually (eventually_nhdsWithin_iff.mp he)] with z hz hp' he' h
  have hbp : 0 < B z := mul_pos h hp'
  have he₁ : f ((B z)^d) = H (B z) * (B z)^d :=
    (div_eq_iff (pow_pos hbp d).ne').mp (he' hbp)
  have he₂ : (B z)^d = z.1^d * U z := by unfold B; rw [mul_pow,hz]
  rw [he₂] at he₁
  change f (z.1^d * U z) = _
  rw [he₁]
  ring

namespace Shape
variable (S : Shape f)

@[simp] lemma origin : S.G 0 = 0 := S.zero.self_of_nhds

lemma slope :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^S.d) = s^S.d*S.G (s,0) ∧
      deriv f (s^S.d) = deriv (fun u => S.G (s,u)) 0 := by
  filter_upwards [(Division.slice S.eq).filter_mono nhdsWithin_le_nhds,
    (Division.slice_analytic S.regular).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s he ha hs
  have hr := (pow_pos (show 0 < s from hs) S.d).ne'
  have h : (fun r => f r) =ᶠ[𝓝 (s^S.d)] fun r => s^S.d*S.G (s,r/s^S.d-1) := by
    have ht : Tendsto (fun r => r/s^S.d-1) (𝓝 (s^S.d)) (𝓝 0) := by
      simpa [div_self hr] using (show ContinuousAt (fun r => r/s^S.d-1) (s^S.d) by fun_prop).tendsto
    filter_upwards [ht.eventually he] with r hh
    simpa [mul_div_cancel₀ _ hr] using hh hs
  refine ⟨by simpa using he.self_of_nhds hs,?_⟩
  have hd := ((hasDerivAt_id' (s^S.d)).div_const (s^S.d)).sub_const 1
  have h₁ : HasDerivAt (fun u => S.G (s,u)) (deriv (fun u => S.G (s,u)) 0)
      (s^S.d/s^S.d-1) := by
    rw [div_self hr,sub_self]
    exact ha.differentiableAt.hasDerivAt
  have h₂ := (((h₁.comp (s^S.d) (h := fun r => r/s^S.d-1) hd).const_mul (s^S.d)).congr_of_eventuallyEq h).deriv
  rw [h₂]
  field_simp

end Shape

end Cut
end System
end STLC3
