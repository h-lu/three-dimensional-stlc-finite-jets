/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Statement
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Superposition

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (K : Type*) [TopologicalSpace K] [CompactSpace K]
  {n : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G)

def liftMap : (Π _ : Fin n, C(K,E)) →ₘₗ[ℝ] C(K,G) where
  toFun f := ⟨fun x => A (fun i => f i x),
    A.cont.comp (continuous_pi (fun i => (f i).continuous))⟩
  map_update_add' f i g h := by
    ext x
    have he (v : C(K,E)) : (fun j => Function.update f i v j x) =
        Function.update (fun j => f j x) i (v x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, he, A.map_update_add]
  map_update_smul' f i c g := by
    ext x
    have he (v : C(K,E)) : (fun j => Function.update f i v j x) =
        Function.update (fun j => f j x) i (v x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, he, A.map_update_smul, RingHom.id_apply]

lemma liftMap_bound (f : Fin n → C(K,E)) :
    ‖liftMap K A f‖ ≤ ‖A‖ * ∏ i, ‖f i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact (A.le_opNorm (fun i => f i x)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i).norm_coe_le_norm x))
    (norm_nonneg _))

def lift (p : FormalMultilinearSeries ℝ E G) : FormalMultilinearSeries ℝ C(K,E) C(K,G) :=
  fun i => (liftMap K (p i)).mkContinuous _ (liftMap_bound K (p i))

lemma radius (p : FormalMultilinearSeries ℝ E G) : p.radius ≤ (lift K p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n =>
    (liftMap K (p n)).mkContinuous_norm_le (norm_nonneg _) (liftMap_bound K (p n)))

/-- Analytic pointwise substitution on a compact parameter space. Only the germ
of the original map is needed. The lifted map is defined by its power series. -/
theorem analytic [CompleteSpace G] {f : E → G} (hf : AnalyticAt ℝ f 0) :
    ∃ V : C(K,E) → C(K,G), AnalyticAt ℝ V 0 ∧
      ∀ᶠ q in 𝓝 (0 : C(K,E)), ∀ x, V q x = f (q x) := by
  obtain ⟨p, r, hp⟩ := hf
  have hR := hp.r_le.trans (radius K p)
  refine ⟨(lift K p).sum, ⟨_, _, (lift K p).hasFPowerSeriesOnBall (hp.r_pos.trans_le hR)⟩, ?_⟩
  filter_upwards [eball_mem_nhds (0 : C(K,E)) hp.r_pos] with q hq
  intro x
  have hx : q x ∈ eball (0 : E) r := by
    rw [mem_eball, edist_zero_right] at hq ⊢
    exact lt_of_le_of_lt (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (q.norm_coe_le_norm x)) hq
  have hs := (ContinuousMap.evalCLM ℝ (M := G) x).hasSum
    ((lift K p).hasSum (eball_subset_eball hR hq))
  have ht := hp.hasSum hx
  rw [zero_add] at ht
  exact hs.unique ht

end Superposition
end STLC3
