/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Reachable
public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local jet estimates

No global analyticity, radius uniform across perturbations or bound on m is
assumed. Only diagonal values of power-series coefficients are compared.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

open Asymptotics
variable {m n N : ℕ} {f g : Field} {X Y : System m}

lemma jet_remainder (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ n ≤ N, iteratedFDeriv ℝ n f 0 = iteratedFDeriv ℝ n g 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 (0 : State), ‖f q - g q‖ ≤ C * ‖q‖ ^ (N + 1) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨s, hs⟩ := hg
  have hsub := (hp.isBigO_sub_partialSum_pow (N + 1)).sub (hs.isBigO_sub_partialSum_pow (N + 1))
  obtain ⟨r, hr⟩ := hp
  obtain ⟨t, ht⟩ := hs
  have hsum (q : State) : p.partialSum (N + 1) q = s.partialSum (N + 1) q := by
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_congr rfl
    intro k hk
    have hmul : (k.factorial : ℝ) • p k (fun _ => q) = (k.factorial : ℝ) • s k (fun _ => q) := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hr.factorial_smul,
        ht.factorial_smul, he k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    exact (smul_right_injective State hk0) hmul
  obtain ⟨C, hC, hb⟩ := hsub.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb.bound] with q hq
  simpa [hsum] using hq

namespace System

lemma SameJet.zero (h : X.SameJet Y N) :
    Y.drift 0 = X.drift 0 ∧ ∀ j, Y.input j 0 = X.input j 0 := by
  have aux {f g : Field} (e : iteratedFDeriv ℝ 0 f 0 = iteratedFDeriv ℝ 0 g 0) : f 0 = g 0 := by
    simpa using congrArg (fun F => F (0 : Fin 0 → State)) e
  exact ⟨aux (h 0 (Nat.zero_le N)).1, fun j => aux ((h 0 (Nat.zero_le N)).2 j)⟩

lemma SameJet.mono (h : X.SameJet Y N) (hn : n ≤ N) : X.SameJet Y n :=
  fun k hk => h k (hk.trans hn)

/-- One remainder estimate on a whole ball, uniform over the original cube. -/
theorem SameJet.velocity_bound (h : X.SameJet Y N) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ (q : State), ‖q‖ ≤ r → ∀ v : Input m, InCube v →
      ‖Y.velocity v q - X.velocity v q‖ ≤ C * ‖q‖ ^ (N + 1) := by
  obtain ⟨C, hC, hd⟩ := jet_remainder Y.drift_analytic X.drift_analytic
    (fun k hk => (h k hk).1)
  choose A hA hb using fun j => jet_remainder (Y.input_analytic j) (X.input_analytic j)
    (fun k hk => (h k hk).2 j)
  obtain ⟨r, hr, hm⟩ := nhds_basis_closedBall.mem_iff.mp (hd.and (eventually_all.mpr hb))
  refine ⟨C + ∑ i, A i, r, add_pos_of_pos_of_nonneg hC
    (Finset.sum_nonneg (fun i _ => (hA i).le)), hr, ?_⟩
  intro q hq v hv
  obtain ⟨h₀, hi⟩ := hm (show q ∈ closedBall (0 : State) r by simpa using hq)
  rw [velocity, velocity, add_sub_add_comm, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
  simp only [← smul_sub]
  exact (norm_add_le _ _).trans
    (add_le_add h₀ (hv.norm_sum_le (fun j => Y.input j q - X.input j q) hi))

end System

/-- Coordinate directions in the Euclidean norm. -/
def axis (i : Fin 3) : State := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i

/-- Successive ordinary coordinate derivatives, with the outermost index first. -/
def mixed (n : ℕ) : (Fin n → Fin 3) → Field → Field :=
  Nat.rec (motive := fun k => (Fin k → Fin 3) → Field → Field)
    (fun _ f => f)
    (fun _ prev i f x => deriv (fun t : ℝ => prev (Fin.tail i) f (x + t • axis (i 0))) 0) n

/-- Only the germ of f is required for the recursive calculation. -/
lemma mixed_eq {x : State} (hf : AnalyticAt ℝ f x) (i : Fin n → Fin 3) :
    mixed n i f x = iteratedFDeriv ℝ n f x (fun j => axis (i j)) := by
  induction n generalizing x with
  | zero => simp [mixed]
  | succ k ih =>
    let d := axis (i 0)
    let c : ℝ → State := fun t => x + t • d
    have hc : HasDerivAt c d 0 := by
      simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    have hc0 : c 0 = x := by simp [c]
    have hct : Tendsto c (𝓝 0) (𝓝 x) := hc0 ▸ hc.continuousAt
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf.contDiffAt (n := ↑(k + 1))).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    let F : Field := fun y => iteratedFDeriv ℝ k f y (fun j => axis (Fin.tail i j))
    have hF : HasFDerivAt F (fderiv ℝ F x) (c 0) := by
      rw [hc0]
      exact (hd.continuousMultilinear_apply_const _).hasFDerivAt
    rw [hd.iteratedFDeriv_succ_apply_left']
    change deriv (fun t => mixed k (Fin.tail i) f (c t)) 0 = fderiv ℝ F x d
    apply HasDerivAt.deriv
    apply (hF.comp_hasDerivAt 0 hc).congr_of_eventuallyEq
    filter_upwards [hct.eventually hf.eventually_analyticAt] with t ht
    exact ih ht (Fin.tail i)

lemma mixed_iff (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (k : ℕ) :
    iteratedFDeriv ℝ k f 0 = iteratedFDeriv ℝ k g 0 ↔
      ∀ i : Fin k → Fin 3, mixed k i f 0 = mixed k i g 0 := by
  simp only [mixed_eq hf, mixed_eq hg]
  constructor
  · intro h i
    rw [h]
  · intro h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) h

theorem System.sameJet_iff_mixed :
    X.SameJet Y N ↔ ∀ k ≤ N, (∀ i, mixed k i Y.drift 0 = mixed k i X.drift 0) ∧
      ∀ j i, mixed k i (Y.input j) 0 = mixed k i (X.input j) 0 := by
  simp only [System.SameJet, mixed_iff Y.drift_analytic X.drift_analytic,
    mixed_iff (Y.input_analytic _) (X.input_analytic _)]

end STLC3
