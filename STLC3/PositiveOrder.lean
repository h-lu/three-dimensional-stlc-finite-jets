/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceRoot
public import STLC3.PowerUnit

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : A} {f v : A × ℝ → ℝ}

def PositiveOrder (f : A × ℝ → ℝ) (p : A) :=
  ∃ (k : ℕ) (u : A × ℝ → ℝ), AnalyticAt ℝ u (p,0) ∧ 0 < u (p,0) ∧
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), f z = z.2^(k+1) * u z

def Vanishing (f : A × ℝ → ℝ) (p : A) :=
  (∀ᶠ z in 𝓝 (p,(0:ℝ)), f z = 0) ∨ PositiveOrder f p

omit [NormedSpace ℝ A] in
lemma vertical (p : A) : Tendsto (fun s => (p,s)) (𝓝[>] (0:ℝ)) (𝓝 (p,0)) :=
  tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds

lemma UnitForm.vanish (h : UnitForm f p) (hf : f (p,0) = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ f (p,s)) : Vanishing f p := by
  rcases h with h|⟨k,u,hu,hu₀,he⟩
  · exact Or.inl h
  cases k with
  | zero =>
    have hh := he.self_of_nhds
    rw [pow_zero,one_mul] at hh
    exact (hu₀ (hh.symm.trans hf)).elim
  | succ k =>
    refine Or.inr ⟨k,u,hu,?_,he⟩
    refine lt_of_le_of_ne ?_ hu₀.symm
    apply ge_of_tendsto (hu.continuousAt.tendsto.comp (vertical p))
    filter_upwards [hp,(vertical p).eventually he,self_mem_nhdsWithin] with s hs he' hs'
    rw [he'] at hs
    exact nonneg_of_mul_nonneg_right hs (pow_pos (show 0 < s from hs') _)

lemma Vanishing.zero (h : Vanishing f p) : f (p,0) = 0 := by
  rcases h with h|⟨k,u,_,_,he⟩
  · exact h.self_of_nhds
  simpa using he.self_of_nhds

lemma Vanishing.positive (h : Vanishing f p) (hp : ∃ᶠ s in 𝓝[>] (0:ℝ), 0 < f (p,s)) :
    PositiveOrder f p := by
  refine h.resolve_left fun hz => ?_
  obtain ⟨s,hs,he⟩ := (hp.and_eventually ((vertical p).eventually hz)).exists
  exact hs.ne' he

lemma PositiveOrder.pos (h : PositiveOrder f p) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → 0 < f z := by
  obtain ⟨k,u,hu,h₀,he⟩ := h
  filter_upwards [he,hu.continuousAt.eventually (lt_mem_nhds h₀)] with z hz hp ht
  rw [hz]
  exact mul_pos (pow_pos ht _) hp

lemma Vanishing.reparam (h : Vanishing f p) (hv : AnalyticAt ℝ v (p,0)) (hv₀ : 0 < v (p,0)) :
    Vanishing (f ∘ retime v) p := by
  have ht := (retime_analytic hv).continuousAt.tendsto
  rw [retime_base] at ht
  rcases h with hz|⟨k,u,hu,h₀,he⟩
  · exact Or.inl (ht.eventually hz)
  refine Or.inr ⟨k,_,(hv.fun_pow (k+1)).fun_mul
    (hu.comp_of_eq (retime_analytic hv) (retime_base v p)),?_,?_⟩
  · simpa only [Function.comp_apply,retime_base] using mul_pos (pow_pos hv₀ (k+1)) h₀
  filter_upwards [ht.eventually he] with z hz
  simp only [Function.comp_apply,hz,show (retime v z).2 = z.2 * v z from rfl,mul_pow,mul_assoc]

lemma PositiveOrder.pull (h : PositiveOrder f p) {r : ℝ × E → A}
    (hr : AnalyticAt ℝ r 0) (h₀ : r 0 = p) :
    ∃ k, PowerUnit (k+1) (fun s y => f (r (s,y),s)) := by
  obtain ⟨k,u,hu,hu₀,he⟩ := h
  have ht : AnalyticAt ℝ (fun z : ℝ × E => (r z,z.1)) 0 := hr.prod (analytic_fst _)
  refine ⟨k,_,hu.comp_of_eq ht (by simp [h₀]),by simpa [h₀] using hu₀,?_⟩
  have hs := ht.continuousAt.tendsto
  rw [h₀,Prod.fst_zero] at hs
  exact hs.eventually he

end Param
end STLC3
