/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayMarked
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
variable {r : ℝ → ℝ}

lemma positive_lead (ha : AnalyticAt ℝ r 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < r t) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ Leading n r c := by
  obtain ⟨n,c,hc,hn⟩ := Leading.exists_of_nonzero ha (by
    intro h₀
    obtain ⟨_,hs,he⟩ := (h.and (h₀.filter_mono nhdsWithin_le_nhds)).exists
    exact hs.ne' he)
  refine ⟨n,c,lt_of_le_of_ne ?_ hc.symm,hn⟩
  apply ge_of_tendsto hn.scaled
  filter_upwards [h,self_mem_nhdsWithin] with s hs hs'
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (show 0 < s from hs').le _)) hs.le

theorem power_floor (ha : AnalyticAt ℝ r 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < r t) :
    ∃ k : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), t^k ≤ r t := by
  obtain ⟨n,_,hc,u,hu,rfl,he⟩ := positive_lead ha h
  refine ⟨n+1,?_⟩
  have hx := (hu.continuousAt.tendsto.sub (continuousAt_id (x := (0:ℝ))).tendsto)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (hx.eventually_const_le (by simpa using hc : 0 < u 0 - id 0)).filter_mono
      nhdsWithin_le_nhds] with t ht ht' hu'
  rw [ht,pow_succ,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hu') (pow_nonneg (show 0 < t from ht').le _)

/-- Straighten the positive outer radius of an analytic witness to a
pure power, preserving the side of the parameter and all other data. -/
theorem straighten (ha : AnalyticAt ℝ r 0) (h₀ : r 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < r t) :
    ∃ n : ℕ, 0 < n ∧ ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ φ 0 = 0 ∧
      Tendsto φ (𝓝[>] 0) (𝓝[>] 0) ∧ ∀ᶠ t in 𝓝 0, r (φ t) = t^n := by
  obtain ⟨n,_,hc,u,hu,rfl,he⟩ := positive_lead ha h
  have hn : 0 < n := by
    by_contra! hn
    have hn' := Nat.eq_zero_of_le_zero hn
    exact hc.ne (by simpa [hn',h₀] using he.self_of_nhds)
  let y := fun z : ℝ × ℝ => u z.2
  have hy : AnalyticAt ℝ y (0,0) :=
    hu.comp (x := ((0:ℝ),0)) (f := Prod.snd) (analytic_snd _)
  obtain ⟨v,hv,hv₀,hv'⟩ := normalize (f := fun z => r z.2) hn hy hc
    ((continuousAt_snd (p := ((0:ℝ),(0:ℝ)))).tendsto.eventually he)
  let φ := fun t => t * v (0,t)
  have hφ : AnalyticAt ℝ φ 0 :=
    analyticAt_id.fun_mul (hv.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨n,hn,φ,hφ,hφ₀,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,ht.eventually hv'⟩
  · have hlim := hφ.continuousAt.tendsto
    rw [hφ₀] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,(ht.eventually (hv.continuousAt.eventually
    (lt_mem_nhds hv₀))).filter_mono nhdsWithin_le_nhds] with t ht₁ ht₂
  exact mul_pos ht₁ ht₂

end Param
end STLC3
