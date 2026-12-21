/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SuffixDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
variable {m n : ℕ} (i : Fin n → Label m) (X : System m) (j : Fin n)


/-- Differentiate the cancellation in each initial-state direction;
symmetry changes the order to the one used by the adjoint equation. -/
lemma suffix_hessian :
    ∀ᶠ z in 𝓝 (0:Times n × State), (∀ k, k < j → z.1 k = 0) → ∀ v : State,
      fderiv ℝ (fderiv ℝ (flow i X)) z (-unit j,X.vertex (i j) z.2) (0,v) =
      - fderiv ℝ (flow i X) z (0,fderiv ℝ (X.vertex (i j)) z.2 v) := by
  filter_upwards [(cancel_suffix i X j).eventually_nhds,
    (flow_analytic i X).eventually_analyticAt,
    continuousAt_snd.tendsto.eventually (X.velocity_analytic (corner (i j))).eventually_analyticAt]
    with z hh ha hv hz v
  have hu : HasDerivAt (fun s : ℝ => z.2+s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z.2
  have hd := (hasDerivAt_const 0 z.1).prodMk hu
  have he : (z.1,z.2+(0:ℝ) • v) = z := by simp
  have hd' := ha.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd he.symm
  have hx : HasDerivAt (fun s : ℝ => X.vertex (i j) (z.2+s • v))
      (fderiv ℝ (X.vertex (i j)) z.2 v) 0 :=
    hv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)
  have h := hd'.clm_apply ((hasDerivAt_const _ (-unit j)).prodMk hx)
  simp only [Function.comp_apply,zero_smul,add_zero,Prod.mk.eta] at h
  have ht : Tendsto (fun s : ℝ => (z.1,z.2+s • v)) (𝓝 0) (𝓝 z) := by
    simpa using hd.continuousAt.tendsto
  have hsym := (ha.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  rw [hsym.eq (-unit j,X.vertex (i j) z.2) (0,v)]
  apply eq_neg_of_add_eq_zero_left
  apply h.unique
  apply (hasDerivAt_const _ _).congr_of_eventuallyEq
  exact (ht.eventually hh).mono fun _ hs => hs hz

end Times
end STLC3
