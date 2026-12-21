/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion.Remove

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v q p a b : ℝ → E} {e : E} {t d m c δ η C r w : ℝ} {k K : ℝ → ℝ}


/-- Primitive of the nonnegative added speed. -/
structure Mass (k K : ℝ → ℝ) (m : ℝ) : Prop where
  zero : K 0 = 0
  derivative : ∀ t ∈ UnitTime, HasDerivAt K (k t) t
  positive : ∀ t ∈ UnitTime, 0 ≤ K t
  upper : ∀ t ∈ UnitTime, K t ≤ K 1
  lower : m ≤ K 1

theorem primitive (hc : ContinuousOn k UnitTime) (hp : ∀ t ∈ UnitTime, 0 ≤ k t)
    (hm : ∀ t ∈ UnitTime, m ≤ k t) : ∃ K, Mass k K m := by
  let g := fun t => k (projIcc (0:ℝ) 1 zero_le_one t).val
  have hg : Continuous g := hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun _ => Subtype.property _)
  have he (t : ℝ) (ht : t ∈ UnitTime) : g t = k t := by
    simp [g,projIcc_of_mem _ ht]
  have hn (t : ℝ) : 0 ≤ g t := hp _ (Subtype.property _)
  let K := fun t => ∫ s in (0:ℝ)..t, g s
  have hi : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable _ _
  refine ⟨K,by simp [K],?_,?_,?_,?_⟩
  · intro t ht
    rw [← he t ht]
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  · exact fun t ht => intervalIntegral.integral_nonneg ht.1 (fun s _ => hn s)
  · exact fun t ht => intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall hn) hi
  have h := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c := m)) hi
    (fun t ht => (hm t ht).trans_eq (he t ht).symm)
  simpa [K] using h

end Motion.Remove
end STLC3
