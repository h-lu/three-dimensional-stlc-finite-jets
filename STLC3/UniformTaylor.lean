/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- A closed neighborhood and a quantitative power remainder without any
compactness requirement on the directions in the parameter space. -/
theorem series_remainder {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} {p : FormalMultilinearSeries ℝ E H}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z, ‖z‖ ≤ r →
      ‖f z - p.partialSum (n+1) z‖ ≤ C * ‖z‖^(n+1) := by
  obtain ⟨C, hC, he⟩ := (hp.isBigO_sub_partialSum_pow (n+1)).exists_pos
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp he.bound
  exact ⟨C, r, hC, hr, fun z hz => by
    simpa using hr' (show z ∈ closedBall (0 : E) r by simpa using hz)⟩

lemma series_bound {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (p : FormalMultilinearSeries ℝ E H) (k : ℕ) (r : ℝ) :
    ∃ C : ℝ, ∀ x : E, ‖x‖ ≤ r → ‖p k (fun _ => x)‖ ≤ C := by
  refine ⟨‖p k‖ * r^k, ?_⟩
  intro x hx
  refine ((p k).le_opNorm (fun _ => x)).trans ?_
  simp only [Finset.prod_const, Finset.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)

namespace System
namespace Response

variable {m : ℕ} {X : System m} (R : Response X)

def series := R.analytic.choose

theorem hasSeries : HasFPowerSeriesAt R.value R.series 0 := R.analytic.choose_spec

/-- Uniform expansion of the full rescaled path, simultaneously for all controls,
all sufficiently small times and all initial states in a fixed neighborhood. -/
theorem signal_taylor (n : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {T : ℝ} {a : State} {w : Signal m} {q : ℝ → State},
      0 ≤ T → T + ‖a‖ ≤ δ → X.Solves w.val a T q →
        ∀ s : UnitTime, ‖q (T*s.val) -
          R.series.partialSum (n+1) (T • (w.dilate T).driver, a) s‖ ≤ C * (T + ‖a‖)^(n+1) := by
  obtain ⟨r, hr, hrep⟩ := R.uniform
  obtain ⟨C, d, hC, hd, he⟩ := series_remainder R.hasSeries n
  have hm : 0 < (m+1:ℝ) := by positivity
  refine ⟨C * (m+1:ℝ)^(n+1), min r (d/(m+1)), by positivity, lt_min hr (div_pos hd hm), ?_⟩
  intro T a w q hT hs hq
  obtain ⟨ht, ht'⟩ := le_min_iff.mp hs
  have hw' := hrep hT ((le_add_of_nonneg_right (norm_nonneg _)).trans ht)
    ((le_add_of_nonneg_left hT).trans ht) hq
  let z : Param m := (T • (w.dilate T).driver, a)
  have hbound : ‖z‖ ≤ (T + ‖a‖) * (m+1:ℝ) :=
    param_bound (w.dilate T) (by rw [abs_of_nonneg hT]; exact le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left hT)
  have hx := he z (by exact hbound.trans ((le_div_iff₀ hm).mp ht'))
  intro s
  change ‖hq.rescale hT s - _‖ ≤ _
  rw [← hw']
  refine ((R.value z - R.series.partialSum (n+1) z).norm_coe_le_norm s).trans (hx.trans ?_)
  calc
    _ ≤ C * ((T + ‖a‖) * (m+1:ℝ))^(n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbound _) hC.le
    _ = _ := by rw [mul_pow]; ring

theorem uniform_taylor (n : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {T : ℝ} {a : State} {u : Control m} {q : ℝ → State},
      0 ≤ T → T + ‖a‖ ≤ δ → Admissible u T → X.Solves u a T q →
      ∃ w : Signal m, u =ᵐ[volume.restrict (Icc 0 T)] w.val ∧
        ∀ s : UnitTime, ‖q (T*s.val) -
          R.series.partialSum (n+1) (T • (w.dilate T).driver, a) s‖ ≤ C * (T + ‖a‖)^(n+1) := by
  obtain ⟨C, δ, hC, hδ, he⟩ := R.signal_taylor n
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro T a u q hT ht hu hq
  obtain ⟨w, hw⟩ := hu.signal
  exact ⟨w, hw, he hT ht (hq.change_control hw)⟩


/-- The degree-k coefficient with a fixed normalized control on [0,1]. -/
def coeff (w : Signal m) (k : ℕ) : PathSpace :=
  R.series k (fun _ => (w.driver, 0))

lemma expansion (w : Signal m) (n : ℕ) (T : ℝ) (s : UnitTime) :
    R.series.partialSum (n+1) (T • w.driver, 0) s =
      ∑ k ∈ Finset.range (n+1), T^k • R.coeff w k s := by
  rw [FormalMultilinearSeries.partialSum, ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have he := (R.series k).map_smul_univ (fun _ => T) (fun _ => (w.driver, 0))
  simp only [Finset.prod_const, Finset.card_fin, Prod.smul_mk, smul_zero] at he
  rw [he]
  rfl

/-- Every expansion uses the same normalized signal at every order. -/
theorem homogeneous_taylor (n : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {T : ℝ} {w : Signal m} {q : ℝ → State},
      0 ≤ T → T ≤ δ → X.Solves w.val 0 T q →
      ∀ s : UnitTime, ‖q (T*s.val) -
        ∑ k ∈ Finset.range (n+1), T^k • R.coeff (w.dilate T) k s‖ ≤ C * T^(n+1) := by
  obtain ⟨C, δ, hC, hδ, he⟩ := R.signal_taylor n
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro T w q hT ht hq s
  simpa only [R.expansion, norm_zero, add_zero] using he hT (by simpa using ht) hq s

lemma coeff_bound (k : ℕ) : ∃ C : ℝ, ∀ w : Signal m, ∀ s : UnitTime, ‖R.coeff w k s‖ ≤ C := by
  obtain ⟨C, hC⟩ := series_bound R.series k (m+1:ℝ)
  refine ⟨C, ?_⟩
  intro w s
  have hw : ‖(w.driver, (0 : State))‖ ≤ (m+1:ℝ) := by
    rw [Prod.norm_def, norm_zero]; exact max_le w.driver_norm (by positivity)
  refine ((R.coeff w k).norm_coe_le_norm s).trans ?_
  exact hC (w.driver,0) hw

end Response
end System
end STLC3
