/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RouteFamily
public import STLC3.Gain
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : System m} {F : Frame} {L : State →L[ℝ] ℝ} {R H : ℝ}
    {P Q : E → Prop} {a b : E → State} {S T d e : E → ℝ}

namespace System

lemma Route.widen {a b : State} {T d ε : ℝ} (h : X.Route L R a b T d ε) (hr : R ≤ H) :
    X.Route L H a b T d ε := by
  obtain ⟨u,p,w,h⟩ := h
  have he := mul_le_mul_of_nonneg_right hr h.mass
  exact ⟨u,p,w,h.duration,h.mass,h.error,h.int,h.height,h.cone.trans he,h.finish,
    fun t ht => (h.before _ ht).trans (add_le_add he le_rfl),
    fun t ht => (h.after _ ht).trans (add_le_add he le_rfl)⟩

namespace RouteFamily

lemma widen (h : X.RouteFamily L R P a b T d) (hr : R ≤ H) :
    X.RouteFamily L H P a b T d :=
  ⟨h.test,h.time,h.time_zero,h.mass,h.mass_zero,h.actual.mono (by
    intro x hx hp
    obtain ⟨t,ht,hh⟩ := hx hp
    exact ⟨t,ht,hh.widen hr⟩)⟩

lemma nonneg (h : X.RouteFamily L R P a b T d) :
    ∀ᶠ x in 𝓝 0, P x → 0 ≤ d x := by
  filter_upwards [h.actual] with x hx hp
  obtain ⟨_,_,_,_,_,hh⟩ := hx hp
  exact hh.mass

variable [FiniteDimensional ℝ E]

theorem comparison (ha : X.RouteFamily F.Z R P (fun _ => 0) a S d)
    (hb : X.opposite.RouteFamily (-F.Z) R Q (fun _ => 0) b T e)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (han : AnalyticAt ℝ (fun x => b x - a x) 0) (h₀ : b 0 = a 0)
    (hR : 0 ≤ R) :
    ∀ᶠ x in 𝓝 0, P x → Q x →
      0 ≤ F.Z (b x - a x) → ‖b x-a x‖ ≤ R * F.Z (b x-a x) →
      d x = 0 ∧ e x = 0 ∧ b x = a x := by
  have hr : X.RouteFamily F.Z R Q b (fun _ => 0) T e := by
    simpa only [opposite_opposite,neg_neg] using hb.reflect
  have he := ((ha.join (jump (a := a) (b := b) han h₀)).join hr).no_return ho hX hf hR
  filter_upwards [ha.nonneg,hb.nonneg,he] with x hd he hx hp hq hz hle
  have hzero := hx ⟨⟨hp,hz,hle⟩,hq⟩
  have hd' := hd hp
  have he' := he hq
  have hh : F.Z (b x-a x) = 0 := by linarith
  rw [hh,mul_zero] at hle
  exact ⟨by linarith,by linarith,sub_eq_zero.mp (norm_le_zero_iff.mp hle)⟩

theorem gain_nonpos (ha : X.RouteFamily F.Z R P (fun _ => 0) a S d)
    (hb : X.opposite.RouteFamily (-F.Z) R Q (fun _ => 0) b T e)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (han : AnalyticAt ℝ (fun x => b x - a x) 0) (h₀ : b 0 = a 0)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 0, P x → Q x → F.gain c (a x) (b x) ≤ 0 := by
  let U := F.invNorm * (c⁻¹ + 1)
  have hU : 0 ≤ U := mul_nonneg F.invNorm_nonneg (by positivity)
  have hh := comparison (ha.widen (le_max_left R U)) (hb.widen (le_max_left R U))
    ho hX hf han h₀ (hU.trans (le_max_right _ _))
  filter_upwards [hh] with x hx hp hq
  by_cases he : a x - b x = 0
  · simp [Frame.gain,sub_eq_zero.mp he]
  have h : 0 < F.Z (a x-b x) + c*‖F.P (a x-b x)‖ := by
    apply Frame.strict_slope hc _ he
    intro hz
    rw [← neg_sub, map_neg,neg_neg] at hz
    rw [← neg_sub (b x) (a x),map_neg,neg_neg,norm_neg]
    by_contra! hle
    have hb' := hx hp hq hz.le (hle.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le))
    exact he (sub_eq_zero.mpr hb'.2.2.symm)
  rw [map_sub,map_sub] at h
  unfold Frame.gain
  linarith

end RouteFamily
end System
end STLC3
