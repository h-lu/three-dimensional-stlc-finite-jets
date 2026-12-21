/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame

variable {F : Frame} {m : ℕ} {X : System m} {u : Control m} {b : ℝ≥0}
    {q : ℝ → State} {G : Plane → ℝ} {c T α : ℝ}

def LowerAt (X : System m) (F : Frame) (G : Plane → ℝ) (α : ℝ) (x : Plane) : Prop :=
  ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt G D x ∧
    ∀ j, -α ≤ F.residual D (X.vertex j) x (G x)

/-- Integration along a good translate. The signal and its true trajectory are
unchanged. Only the point of evaluation of the graph has been translated. -/
theorem translated_estimate (B : X.Region)
    (hT : 0 ≤ T) (hu : Admissible u T) (hq : X.Solves u 0 T q)
    (hqb : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ B.r) (hp : F.P (q T) = 0) (hz : F.Z (q T) ≤ 0)
    (hg : LipschitzOnWith b G (ball 0 c)) (h₀ : G 0 = 0)
    (hα : 0 ≤ α) (ht : F.loss B b * T ≤ 1/2) (v : Plane)
    (hmem : ∀ t ∈ Icc 0 T, F.P (q t) + v ∈ ball 0 c ∧
      ‖F.point (F.P (q t) + v) (G (F.P (q t) + v))‖ ≤ B.r)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), F.LowerAt X G α (F.P (q t) + v)) :
    ∀ t ∈ Icc 0 T, |F.Z (q t) - G (F.P (q t) + v)| ≤
      2 * (b * ‖v‖ + (α + F.loss B b * ‖v‖)*T) := by
  let p := fun t => F.P (q t) + v
  let y := fun t => F.Z (q t) - G (p t)
  have happ : AbsolutelyContinuousOnInterval p 0 T :=
    (isometry_add_right v).lipschitzWith.comp_absolutelyContinuousOnInterval
      (F.P.lipschitzWith.comp_absolutelyContinuousOnInterval hq.ac)
  have hm : MapsTo p (uIcc 0 T) (ball 0 c) := by
    rw [uIcc_of_le hT]
    exact fun t ht => (hmem t ht).1
  have hy : AbsolutelyContinuousOnInterval y 0 T :=
    (F.Z.lipschitzWith.comp_absolutelyContinuousOnInterval hq.ac).sub
      (hg.comp_absolutelyContinuousOnInterval hm happ)
  have hv : v ∈ ball 0 c := by simpa [hq.initial] using (hmem 0 (left_mem_Icc.mpr hT)).1
  have ha := abs_le.mp (graph_bound hg h₀ hv)
  have hk := F.loss_nonneg B b
  apply ac_two_ends hy hT hk (by positivity) ht
  · simp only [y, p, hq.initial, map_zero, zero_add]
    linarith [ha.2]
  · simp only [y, p, hp, zero_add]
    linarith [ha.1]
  filter_upwards [hd, hq.equation, ae_restrict_mem measurableSet_Icc] with t hdt hqt ht'
  obtain ⟨D, hD, hres⟩ := hdt
  have hder : HasDerivAt y (F.normal D (X.velocity (u t) (q t))) t :=
    (F.Z.hasFDerivAt.comp_hasDerivAt t hqt).sub
      (hD.comp_hasDerivAt t ((F.P.hasFDerivAt.comp_hasDerivAt t hqt).add_const v))
  rw [hder.deriv]
  exact lower_shifted B (hu.2 t ht') (hqb t ht') (grad_bound hg (hmem t ht').1 hD)
    (hmem t ht').2 hres

/-- Comparison on the actual projection even if it lies in the exceptional null set.
S is the open region where the residual inequality is imposed. -/
theorem graph_estimate (B : X.Region)
    (hT : 0 ≤ T) (hu : Admissible u T) (hq : X.Solves u 0 T q)
    (hqb : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ B.r) (hp : F.P (q T) = 0) (hz : F.Z (q T) ≤ 0)
    (hg : LipschitzOnWith b G (ball 0 c)) (h₀ : G 0 = 0)
    (hα : 0 ≤ α) (ht : F.loss B b * T ≤ 1/2) {S : Set Plane}
    (hm : ∀ᶠ v in 𝓝 (0 : Plane), ∀ t ∈ Icc 0 T, F.P (q t) + v ∈ S ∧
      F.P (q t) + v ∈ ball 0 c ∧ ‖F.point (F.P (q t) + v) (G (F.P (q t) + v))‖ ≤ B.r)
    (hd : ∀ᵐ x ∂volume, x ∈ S → F.LowerAt X G α x) :
    ∀ t ∈ Icc 0 T, |F.Z (q t) - G (F.P (q t))| ≤ 2 * (α*T) := by
  intro t ht'
  have hc : ContinuousOn (fun s => F.P (q s)) (Icc 0 T) :=
    F.P.continuous.comp_continuousOn hq.continuousOn
  have hx : F.P (q t) ∈ ball 0 c := by simpa using (hm.self_of_nhds t ht').2.1
  have hgc : ContinuousAt (fun v => G (F.P (q t) + v)) 0 := by
    have hcg : ContinuousAt G (F.P (q t) + 0) :=
      hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using hx))
    exact hcg.comp (continuousAt_const.add continuousAt_id)
  by_contra! hfail
  have hlt : ∀ᶠ v in 𝓝 (0 : Plane),
      2 * (b * ‖v‖ + (α + F.loss B b * ‖v‖)*T) < |F.Z (q t) - G (F.P (q t) + v)| :=
    ContinuousAt.eventually_lt (by fun_prop) (continuousAt_const.sub hgc).abs (by simpa)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hm.and hlt)
  obtain ⟨v, hv, hd'⟩ := exists_translate hd hc hδ
  obtain ⟨hmv, hltv⟩ := hsub (show v ∈ ball 0 δ by simpa using hv)
  refine hltv.not_ge (translated_estimate B hT hu hq hqb hp hz hg h₀ hα ht v
    (fun r hr => (hmv r hr).2) ?_ t ht')
  filter_upwards [hd', ae_restrict_mem measurableSet_Icc] with r hdr hr
  exact hdr (hmv r hr).1

end Frame
end STLC3
