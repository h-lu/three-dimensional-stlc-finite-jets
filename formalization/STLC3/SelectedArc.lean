/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreBoundary

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Radius

lemma root_analytic {f : ℝ → ℝ} (hf : one.known f) (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ d : ℕ, 0 < d ∧ ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = u s := by
  rcases series hf with h|⟨d,k,h⟩
  · exact ⟨1,one_pos,fun _ => 0,analyticAt_const,rfl,by simpa [Vanishes] using h⟩
  have hp := h.positive ht
  obtain ⟨hd,u,hu,_,he⟩ := h
  refine ⟨d,hd,fun s => s^k.toNat * u s,(analyticAt_id.fun_pow k.toNat).fun_mul hu,
    by simp [zero_pow (show k.toNat ≠ 0 by omega)],?_⟩
  simpa only [← zpow_natCast,Int.toNat_of_nonneg hp.le] using he

lemma tuple_arc [FiniteDimensional ℝ E] {f : ℝ → E} (hf : one.Tuple f)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ d : ℕ, 0 < d ∧ ∃ u : ℝ → E, AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = u s := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L := fun i => (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  choose d hd u hu hu' he using fun i => root_analytic (hf (L i))
    (by simpa [Function.comp_def] using ((L i).continuous.tendsto 0).comp ht)
  let D := ∏ i, d i
  have hD : 0 < D := Finset.prod_pos fun i _ => hd i
  let k := fun i => D / d i
  have hk (i) : 0 < k i := Nat.div_pos (Nat.le_of_dvd hD
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) (hd i)
  let g := fun s i => u i (s ^ k i)
  have hg : AnalyticAt ℝ g 0 := AnalyticAt.pi (f := fun i s => u i (s^k i))
    fun i => (hu i).comp_of_eq (analyticAt_id.fun_pow (k i)) (zero_pow (hk i).ne')
  have hg₀ : g 0 = 0 := by ext i; simp [g,zero_pow (hk i).ne',hu']
  refine ⟨D,hD,e.symm ∘ g,(e.symm.toContinuousLinearMap.analyticAt _).comp hg,
    by simp [hg₀],?_⟩
  filter_upwards [eventually_all.mpr (fun i => (powers (hk i)).eventually (he i))] with s hs
  apply e.injective
  rw [Function.comp_apply,e.apply_symm_apply]
  funext i
  have hv : k i * d i = D := Nat.div_mul_cancel (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have hh := hs i
  rw [← pow_mul,hv] at hh
  exact hh

end Radius

theorem Rel.arc [FiniteDimensional ℝ E] {P : E → Prop} (h : Rel P)
    (he : ∃ᶠ x in 𝓝 0, P x) : ArcThrough P := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hy := Func.snd (E := ℝ) (F := E)
  have ht := (h.comp hy).and (((Func.linear e.toContinuousLinearMap).comp hy).norm.lt Func.fst)
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ x, P x ∧ ‖e x‖ < r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (he.and_eventually ((e.continuous.tendsto 0).norm.eventually_lt_const
      (by simpa using (show 0 < r from hr) : ‖e 0‖ < r))).exists
  obtain ⟨f,hf,hf'⟩ := ht.select Radius.regular.point hh.frequently
  have hlim : Tendsto (fun r => e (f r)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (hf'.mono fun _ hx => hx.2.le)
    exact tendsto_id'.mpr nhdsWithin_le_nhds
  have hlim' : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (e.symm.continuous.tendsto _).comp hlim
  obtain ⟨d,hd,u,hu,h₀,he'⟩ := Radius.tuple_arc hf hlim'
  exact ⟨u,hu,h₀,(he'.and ((Radius.powers hd).eventually hf')).mono fun _ hx => hx.1 ▸ hx.2.1⟩

end Tame
end STLC3
