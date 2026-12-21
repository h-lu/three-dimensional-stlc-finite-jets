/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Module

namespace Times
variable {m n : ℕ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {ι : Type*} [Fintype ι] [Nonempty ι] {j : ι ↪ Fin n}
    {t : ℝ → EuclideanSpace ℝ ι → Times n}

def longest (j : ι ↪ Fin n) (v : Times n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => v (j k))

lemma le_longest (j : ι ↪ Fin n) (v : Times n) (k : ι) :
    v (j k) ≤ longest j v := Finset.le_sup' (fun k => v (j k)) (Finset.mem_univ k)

lemma row_bound (h : ∀ k, ∃ a, PowerUnit (a+1) (fun s y => t s y (j k))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < longest j (t s 0) ∧
      (DifferentiableAt ℝ (t s) 0 → ∀ w,
        ‖select j (fderiv ℝ (t s) 0 w)‖ ≤ C * longest j (t s 0) * ‖w‖) := by
  choose a ha using h
  choose C hc hb using fun k => (ha k).row
  let M := Finset.univ.sup' Finset.univ_nonempty C
  have hm (k : ι) : C k ≤ M := Finset.le_sup' C (Finset.mem_univ k)
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hp := (hc k₀).trans_le (hm k₀)
  have hn := Fintype.card_pos (α := ι)
  refine ⟨Real.sqrt (Fintype.card ι)*M,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hb,eventually_all.mpr (fun k => (ha k).pos)] with s hs hu
  have hp' := (hu k₀).trans_le (le_longest j (t s 0) k₀)
  refine ⟨hp',?_⟩
  intro hd w
  rw [mul_assoc (Real.sqrt _),mul_assoc (Real.sqrt _)]
  apply select_bound _ _ (by positivity)
  intro k
  have he := (ContinuousLinearMap.proj (j k) : Times n →L[ℝ] ℝ).hasFDerivAt.comp 0 hd.hasFDerivAt
  have he' : fderiv ℝ (fun y => t s y (j k)) 0 w = (fderiv ℝ (t s) 0 w) (j k) :=
    DFunLike.congr_fun he.fderiv w
  rw [← he']
  exact (hs k w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hm k) (le_longest j (t s 0) k) (hu k).le hp.le) (norm_nonneg _))

lemma diff_slice {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {f : ℝ → E → W}
    (h : AnalyticAt ℝ (Function.uncurry f) 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (f s) 0 := by
  have ht : Tendsto (fun s : ℝ => (s,(0:E))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) tendsto_id).prodMk_nhds
      tendsto_const_nhds
  filter_upwards [ht.eventually h.eventually_analyticAt] with s hs
  exact (hs.comp (f := fun y : E => (s,y)) (x := 0)
    (analyticAt_const.prod analyticAt_id)).differentiableAt

/-- The selected-coordinate inequality in §13. The positive constant
is chosen before the time parameter and the exceptional subspace. -/
theorem subh {l r : ℝ → ℝ} {ρ : ℝ → Times n}
    {q : ℝ → EuclideanSpace ℝ ι → State}
    {g : ℝ → EuclideanSpace ℝ ι → (Plane →L[ℝ] ℝ)}
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < l s ∧ 0 < r s ∧ ∀ᶠ y in 𝓝 0,
      Critical F i X (l s) (adjust j (ρ s) (r s) y) (q s y) (g s y) (t s y))
    (hq : AnalyticAt ℝ (Function.uncurry q) 0)
    (hg : AnalyticAt ℝ (Function.uncurry g) 0)
    (ht : AnalyticAt ℝ (Function.uncurry t) 0)
    (hd : ∀ k, ∃ a, PowerUnit (a+1) (fun s y => t s y (j k))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∃ G : Submodule ℝ (EuclideanSpace ℝ ι), Fintype.card ι ≤ finrank ℝ G + 7 ∧
        ∀ v, Active (t s 0) v → F.horizontalDeriv (endpoint i X (q s 0)) (t s 0) v = 0 →
          c * (l s * r s) / longest j (t s 0) * ‖G.starProjection (select j v)‖^2 ≤
            F.H (g s 0) (endpoint i X (q s 0)) (t s 0) v v := by
  obtain ⟨C,hC,hb⟩ := row_bound hd
  refine ⟨C⁻¹,by positivity,?_⟩
  filter_upwards [h,hb,diff_slice hq,diff_slice hg,diff_slice ht] with s hs hx h₁ h₂ h₃
  obtain ⟨G,hG,he⟩ := subh_point hs.2.2 h₁.hasFDerivAt h₂.hasFDerivAt h₃.hasFDerivAt
    hs.1 hs.2.1 (mul_pos hC hx.1) (hx.2 h₃)
  refine ⟨G,hG,?_⟩
  intro v hv hy
  apply (mul_le_mul_iff_right₀ (mul_pos hC hx.1)).mp
  refine le_trans (le_of_eq ?_) (he v hv hy)
  have hp := hx.1
  field_simp

end Times
end STLC3
