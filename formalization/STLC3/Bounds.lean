/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Statement
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

variable {m : ℕ} {τ : ℝ} {u : Control m}

lemma Admissible.mono (hu : Admissible u τ) {s : ℝ} (hs : s ≤ τ) : Admissible u s :=
  ⟨hu.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hs) le_rfl),
   fun t ht => hu.2 t (Icc_subset_Icc_right hs ht)⟩

lemma admissible_zero (m : ℕ) (T : ℝ) : Admissible (0 : Control m) T :=
  ⟨aemeasurable_const, fun _ _ _ => by simp⟩

lemma InCube.norm_sum_le {v : Input m} (hv : InCube v) (g : Fin m → State)
    {b : Fin m → ℝ} (hg : ∀ i, ‖g i‖ ≤ b i) :
    ‖∑ j, v j • g j‖ ≤ ∑ j, b j := by
  apply norm_sum_le_of_le
  intro j _
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv j)).trans (hg j)

namespace System

/-- A uniform working neighborhood for an arbitrary number of inputs. -/
structure Region (X : System m) where
  r : ℝ
  K : ℝ
  M : ℝ
  rpos : 0 < r
  Kpos : 0 < K
  Mpos : 0 < M
  drift_cont : ContinuousOn X.drift (closedBall 0 r)
  input_cont : ∀ j, ContinuousOn (X.input j) (closedBall 0 r)
  speed : ∀ {v q}, InCube v → ‖q‖ ≤ r → ‖X.velocity v q‖ ≤ M
  lip : ∀ {v q p}, InCube v → ‖q‖ ≤ r → ‖p‖ ≤ r →
    ‖X.velocity v q - X.velocity v p‖ ≤ K * ‖q - p‖

lemma velocity_sub (X : System m) (v : Input m) (q p : State) :
    X.velocity v q - X.velocity v p =
      X.drift q - X.drift p + ∑ j, v j • (X.input j q - X.input j p) := by
  simp only [velocity, smul_sub, Finset.sum_sub_distrib, add_sub_add_comm]

lemma region_exists (X : System m) : Nonempty (Region X) := by
  obtain ⟨k₀, U, hU, hd⟩ := X.drift_analytic.contDiffAt.exists_lipschitzOnWith
  choose k V hV h using fun i => (X.input_analytic i).contDiffAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (Filter.iInter_mem.mpr hV))
  have hd' := hd.mono (hsub.trans inter_subset_left)
  have hi (j) := (h j).mono (hsub.trans (inter_subset_right.trans (iInter_subset V j)))
  let K := 1 + (k₀ : ℝ) + ∑ j, (k j : ℝ)
  have hk : 0 < K := by unfold K; positivity
  have hb : ∀ {v : Input m} {q p : State}, InCube v → ‖q‖ ≤ r → ‖p‖ ≤ r →
      ‖X.velocity v q - X.velocity v p‖ ≤ K * ‖q - p‖ := by
    intro v q p hv hq hp
    have hq' : q ∈ closedBall (0 : State) r := by simpa using hq
    have hp' : p ∈ closedBall (0 : State) r := by simpa using hp
    rw [velocity_sub]
    refine (norm_add_le _ _).trans ?_
    have h₁ := lipschitzOnWith_iff_norm_sub_le.mp hd' hq' hp'
    have h₂ := hv.norm_sum_le (fun j => X.input j q - X.input j p)
      (fun j => lipschitzOnWith_iff_norm_sub_le.mp (hi j) hq' hp')
    refine (add_le_add h₁ h₂).trans ?_
    unfold K
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let M := K * r + (‖X.drift 0‖ + ∑ j, ‖X.input j 0‖)
  refine ⟨⟨r, K, M, hr, hk, by unfold M; positivity, hd'.continuousOn,
    fun j => (hi j).continuousOn, ?_, hb⟩⟩
  intro v q hv hq
  have h₁ := hb hv hq (p := 0) (by simpa using hr.le)
  rw [sub_zero] at h₁
  refine (norm_le_norm_sub_add (X.velocity v q) (X.velocity v 0)).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left hq hk.le)) ?_)
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (hv.norm_sum_le (fun i => X.input i 0) (fun _ => le_rfl)))

noncomputable def region (X : System m) : Region X := X.region_exists.some

variable {X : System m}

lemma Region.integrable (B : Region X) (hτ : 0 ≤ τ) (hu : Admissible u τ)
    {q : ℝ → State} (hc : ContinuousOn q (Icc 0 τ)) (hq : ∀ t ∈ Icc 0 τ, ‖q t‖ ≤ B.r) :
    IntervalIntegrable (fun t => X.velocity (u t) (q t)) volume 0 τ := by
  have hm : MapsTo q (Icc 0 τ) (closedBall 0 B.r) := fun t ht => by simpa using hq t ht
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ]
  apply IntegrableOn.of_bound measure_Icc_lt_top _ B.M
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact B.speed (hu.2 t ht) (hq t ht)
  · have hd := (B.drift_cont.comp hc hm).aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hi (j) := ((B.input_cont j).comp hc hm).aestronglyMeasurable
      (μ := volume) measurableSet_Icc
    exact hd.add (Finset.aemeasurable_fun_sum _
      (fun j _ => (hu.1.eval j).smul (hi j).aemeasurable)).aestronglyMeasurable

end System
end STLC3
