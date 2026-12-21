/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DerivativeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {X : System m} {T : ℝ}

lemma driver_local {Q : Param m → Prop} (h : ∀ᶠ p in 𝓝 (0:Param m), Q p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {a : State}, |T| ≤ δ → ‖a‖ ≤ δ →
      ∀ w : Signal m, Q (T • w.driver,a) := by
  obtain ⟨r,hr,hh⟩ := (Metric.eventually_nhds_iff_ball (x := (0:Param m))).mp h
  have hp : 0 < (m:ℝ)+1 := by positivity
  refine ⟨(r/2)/(m+1),by positivity,?_⟩
  intro T a ht ha w
  apply hh
  have hb := Response.param_bound w ht ha
  rw [div_mul_cancel₀ _ hp.ne'] at hb
  have hu := hb.trans_lt (half_lt_self hr)
  rw [Prod.norm_def] at hu
  exact Response.pair_mem_ball (x := T • w.driver) (y := a) (max_lt_iff.mp hu).1 (max_lt_iff.mp hu).2

def endMap (X : System m) (p : Param m) : State := X.response.value p finish

lemma endMap_analytic (X : System m) : AnalyticAt ℝ X.endMap 0 :=
  ((ContinuousMap.evalCLM ℝ (M := State) finish).analyticAt _).comp X.response.analytic

lemma endMap_id (X : System m) :
    ∀ᶠ a in 𝓝 (0:State), X.endMap (0,a) = a := by
  have ht : Tendsto (fun a : State => ((0:Driver m),a)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually X.response.solve] with a ha
  unfold endMap
  rw [ha]
  simp only [zero_apply,add_zero]
  rfl

/-- A single germ uniform in the signal, with the signed operator
as parameter. Inverting preserves the analytic estimate at order two. -/
theorem inverse_endMap (X : System m) :
    ∃ (G : Param m → State) (C : ℝ), 0 < C ∧ AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:Param m),
        X.endMap (p.1,G p) = p.2 ∧ G (p.1,X.endMap p) = p.2 ∧
        FlowEstimate (fun a => X.endMap (p.1,a)) p.2 (C*‖p.1‖) ∧
        FlowEstimate (fun a => G (p.1,a)) p.2 (C*‖p.1‖) := by
  obtain ⟨G,hg,hg₀,hi,hi'⟩ := implicit_id X.endMap_analytic X.endMap_id
  have hg' : ∀ᶠ a in 𝓝 (0:State), G (0,a) = a := by
    have ht : Tendsto (fun a : State => ((0:Driver m),a)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hi',X.endMap_id] with a ha he
    rwa [he] at ha
  obtain ⟨C,hC,hc⟩ := Parameter.estimate X.endMap_analytic X.endMap_id
  obtain ⟨D,hD,hd⟩ := Parameter.estimate hg hg'
  refine ⟨G,max C D,lt_max_of_lt_left hC,hg,hg₀,?_⟩
  filter_upwards [hi,hi',hc,hd] with p h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg p.1)),
    h₄.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg p.1))⟩

structure FlowPair (X : System m) (u : Control m) (T δ K : ℝ) where
  f : State → State
  g : State → State
  forward : ∀ a, ‖a‖ ≤ δ → ∃ q, X.Solves u a T q ∧ q T = f a
  backward : ∀ b, ‖b‖ ≤ δ → ∃ q, X.Solves u (g b) T q ∧ q T = b
  left : ∀ a, ‖a‖ ≤ δ → g (f a) = a
  right : ∀ a, ‖a‖ ≤ δ → f (g a) = a
  forward_est : ∀ a, ‖a‖ ≤ δ → FlowEstimate f a (K*T)
  backward_est : ∀ a, ‖a‖ ≤ δ → FlowEstimate g a (K*T)

/-- The bounds following (2.4) for every measurable control, with a common
time and spatial threshold, including the actual inverse flow. -/
theorem uniform_derivatives (X : System m) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {T : ℝ} {u : Control m}, 0 ≤ T → T ≤ δ →
      Admissible u T → Nonempty (X.FlowPair u T δ K) := by
  let B := X.region
  obtain ⟨G,C,hC,hG,hG₀,hp⟩ := X.inverse_endMap
  obtain ⟨r,hr,he⟩ := X.endpoint_uniform
  let b := min r (B.r/2)
  have hb : 0 < b := lt_min hr (half_pos B.rpos)
  have hgb := hG.continuousAt.norm.tendsto.eventually_le_const
    (show ‖G 0‖ < b by simpa [hG₀])
  obtain ⟨d,hd,hz⟩ := driver_local (hp.and hgb)
  let δ := min d (min b (B.horizon/2))
  let K := C * (m+1:ℝ)
  refine ⟨δ,K,lt_min hd (lt_min hb (half_pos B.horizon_pos)),by unfold K; positivity,?_⟩
  intro T u hT ht hu
  obtain ⟨w,hw⟩ := hu.signal
  let A := T • (w.dilate T).driver
  let f := fun a => X.endMap (A,a)
  let g := fun a => G (A,a)
  have ht₁ := ht.trans (min_le_left _ _)
  obtain ⟨ht₂,ht₃⟩ := le_min_iff.mp (ht.trans (min_le_right _ _))
  have hex (a : State) (ha : ‖a‖ ≤ b) : ∃ q, X.Solves u a T q ∧ q T = f a := by
    obtain ⟨q,hq,_,_⟩ := B.uniform_flow hT (ht₃.trans_lt (half_lt_self B.horizon_pos)) hu
      (ha.trans (min_le_right _ _))
    exact ⟨q,hq,(he hT (ht₂.trans (min_le_left _ _)) (ha.trans (min_le_left _ _))
      (hq.change_control hw)).symm⟩
  have hg (a) (ha : ‖a‖ ≤ δ) := hz (T := T) (by rwa [abs_of_nonneg hT])
    (ha.trans (min_le_left _ _)) (w.dilate T)
  have hK : C*‖A‖ ≤ K*T := by
    have hA := Response.driver_bound T (w.dilate T)
    rw [abs_of_nonneg hT] at hA
    exact (mul_le_mul_of_nonneg_left hA hC.le).trans_eq (by unfold K; ring)
  refine ⟨f,g,fun a ha => hex a (ha.trans ((min_le_right _ _).trans (min_le_left _ _))),
    ?_,fun a ha => (hg a ha).1.2.1,fun a ha => (hg a ha).1.1,
    fun a ha => (hg a ha).1.2.2.1.mono hK,fun a ha => (hg a ha).1.2.2.2.mono hK⟩
  intro y hy
  obtain ⟨q,hq,hqe⟩ := hex (g y) (hg y hy).2
  exact ⟨q,hq,hqe.trans (hg y hy).1.1⟩

end System
end STLC3
