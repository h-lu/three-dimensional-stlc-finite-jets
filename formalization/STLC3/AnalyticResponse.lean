/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntegralDriver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {X : System m} {w : Signal m} {T : ℝ} {a : State} {q : ℝ → State}

def constantPath : State →L[ℝ] PathSpace := ContinuousLinearMap.const ℝ UnitTime

lemma time_mem (hT : 0 ≤ T) (s : UnitTime) : T * s.val ∈ Icc 0 T :=
  ⟨mul_nonneg hT s.property.1, mul_le_of_le_one_right hT s.property.2⟩

def Solves.rescale {u : Control m} (hq : X.Solves u a T q) (hT : 0 ≤ T) : PathSpace where
  toFun s := q (T * s.val)
  continuous_toFun := hq.continuousOn.comp_continuous
    (show Continuous (fun s : UnitTime => T * s.val) by fun_prop) (time_mem hT)

lemma Solves.rescale_norm {u : Control m} (hq : X.Solves u a T q)
    (B : Region X) (hT : 0 ≤ T) (hu : Admissible u T) (hs : ‖a‖ + B.M*T < B.r) :
    ‖hq.rescale hT‖ ≤ ‖a‖ + B.M*T := by
  have hm := B.Mpos
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have hi := time_mem hT s
  exact (norm_le_norm_sub_add (q (T*s.val)) a).trans
    (by linarith [hq.displacement B hu hs hi, mul_le_mul_of_nonneg_left hi.2 hm.le])

/-- The normalized equation is an identity for every original trajectory. -/
lemma Solves.rescale_integral (hq : X.Solves w.val a T q) (B : Region X) (hT : 0 ≤ T)
    (hs : ‖a‖ + B.M*T < B.r) {p : FieldPaths m}
    (hp : ∀ s, p s = X.fields (hq.rescale hT s)) :
    hq.rescale hT - (T • (w.dilate T).driver) p = constantPath a := by
  have hu := w.admissible T
  have hqb := fun s hs' => (hq.stays B hu hs s hs').le
  ext s : 1
  let f := fun r => X.velocity (w r) (q r)
  have he := hq.integral B hu hqb (left_mem_Icc.mpr hT) (time_mem hT s)
  rw [hq.initial] at he
  have hei : (w.dilate T).driver p s = ∫ r in (0:ℝ)..s.val, f (T*r) := by
    rw [Signal.driver_eval]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ UnitTime := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) s.property ht
    unfold Signal.integrand
    rw [projIcc_of_mem _ ht', hp]
    rfl
  change q (T*s.val) - T • (w.dilate T).driver p s = a
  rw [hei, intervalIntegral.smul_integral_comp_mul_left, mul_zero]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

abbrev Param (m : ℕ) := Driver m × State

/-- A single analytic germ, evaluated at an integrated control operator and an
initial value, represents the whole trajectory. -/
structure Response (X : System m) where
  lift : PathSpace → FieldPaths m
  subst : ∀ᶠ p in 𝓝 (0 : PathSpace), ∀ s, lift p s = X.fields (p s)
  value : Param m → PathSpace
  analytic : AnalyticAt ℝ value 0
  zero : value 0 = 0
  solve : ∀ᶠ p in 𝓝 (0 : Param m), value p = constantPath p.2 + p.1 (lift (value p))
  recover : ∀ᶠ p in 𝓝 (0 : Driver m × PathSpace), ∀ x : State,
    p.2 - p.1 (lift p.2) = constantPath x → value (p.1,x) = p.2

theorem response_exists (X : System m) : Nonempty (Response X) := by
  obtain ⟨V, hv, hv'⟩ := Superposition.analytic UnitTime X.fields_analytic
  obtain ⟨S, hS, hS₀, hsol, hrec⟩ := OperatorEquation.solve hv
  let f := fun p : Param m => (p.1, constantPath p.2)
  have hf : AnalyticAt ℝ f 0 :=
    (analytic_fst _).prod ((constantPath.analyticAt _).comp (analytic_snd _))
  have hf₀ : f 0 = 0 := by simp [f]
  have hsa : AnalyticAt ℝ S (f 0) := hf₀.symm ▸ hS
  refine ⟨⟨V, hv', S ∘ f, hsa.comp hf, by simp [hf₀, hS₀], ?_, ?_⟩⟩
  · have ht := hf.continuousAt.tendsto
    rw [hf₀] at ht
    exact ht.eventually hsol
  · filter_upwards [hrec] with p hp
    intro x hx
    rw [hx] at hp
    exact hp

def response (X : System m) : Response X := X.response_exists.some


namespace Response

variable (R : Response X) {u : Control m} {δ : ℝ}

lemma driver_bound (T : ℝ) (w : Signal m) : ‖T • w.driver‖ ≤ |T| * (m+1:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (w.linear_bound p) (abs_nonneg _)

lemma param_bound (w : Signal m) (ht : |T| ≤ δ) (ha : ‖a‖ ≤ δ) :
    ‖(T • w.driver, a)‖ ≤ δ * (m+1:ℝ) := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans ht
  rw [Prod.norm_def]
  exact max_le ((driver_bound _ _).trans (mul_le_mul_of_nonneg_right ht (by positivity)))
    (ha.trans (le_mul_of_one_le_right hd (by simp)))

lemma pair_mem_ball {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    {x : E} {y : H} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    (x,y) ∈ ball (0 : E × H) r := by
  rw [mem_ball, dist_zero_right, Prod.norm_def]
  exact max_lt hx hy

/-- Locality of the representation can be chosen uniformly in the representative
w. The time contraction is exactly the one dictated by the original interval. -/
theorem uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {a : State} {w : Signal m} {q : ℝ → State}
      (hT : 0 ≤ T), T ≤ δ → ‖a‖ ≤ δ → ∀ hq : X.Solves w.val a T q,
      R.value (T • (w.dilate T).driver, a) = hq.rescale hT := by
  let B := X.region
  obtain ⟨r, hr, hr'⟩ := (Metric.eventually_nhds_iff_ball (x := (0 : Driver m × PathSpace))).mp R.recover
  obtain ⟨s, hs, hs'⟩ := (Metric.eventually_nhds_iff_ball (x := (0 : PathSpace))).mp R.subst
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t + B.M*t < min B.r (min r s) :=
    ((show ContinuousAt (fun t : ℝ => t + B.M*t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using lt_min B.rpos (lt_min hr hs)))
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * (m+1:ℝ) < r :=
    ((show ContinuousAt (fun t : ℝ => t * (m+1:ℝ)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨δ, hδ, hsize, hmem⟩ := (Eventually.and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin) (h₁.and h₂)).exists
  refine ⟨δ, hδ, ?_⟩
  intro T a w q hT ht ha hq
  have hle := (add_le_add ha (mul_le_mul_of_nonneg_left ht B.Mpos.le)).trans_lt hsize
  obtain ⟨hb, hbs⟩ := lt_min_iff.mp hle
  have hnorm := (hq.rescale_norm B hT (w.admissible _) hb).trans_lt hbs
  obtain ⟨hrq, hsq⟩ := lt_min_iff.mp hnorm
  have hw : ‖T • (w.dilate T).driver‖ < r :=
    (driver_bound _ _).trans_lt ((mul_le_mul_of_nonneg_right
      (by rwa [abs_of_nonneg hT] : |T| ≤ δ) (by positivity)).trans_lt hmem)
  have hpair : (T • (w.dilate T).driver, hq.rescale hT) ∈ ball (0 : Driver m × PathSpace) r := by
    exact pair_mem_ball (x := T • (w.dilate T).driver) (y := hq.rescale hT) (r := r) hw hrq
  have hp := hs' _ (show hq.rescale hT ∈ ball 0 s by simpa using hsq)
  exact hr' _ hpair a (hq.rescale_integral B hT hb hp)

/-- No choice of control representative needs to be carried in reachability. -/
theorem represents :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {a : State} {u : Control m} {q : ℝ → State},
      0 ≤ T → T ≤ δ → ‖a‖ ≤ δ → Admissible u T → X.Solves u a T q →
      ∃ w : Signal m, u =ᵐ[volume.restrict (Icc 0 T)] w.val ∧
        ∀ s : UnitTime, R.value (T • (w.dilate T).driver, a) s = q (T*s.val) := by
  obtain ⟨δ, hδ, he⟩ := R.uniform
  refine ⟨δ, hδ, ?_⟩
  intro T a u q hT ht ha hu hq
  obtain ⟨w, hw⟩ := hu.signal
  refine ⟨w, hw, fun s => ?_⟩
  rw [he hT ht ha (hq.change_control hw)]
  rfl

end Response
end System
end STLC3
