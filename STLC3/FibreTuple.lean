/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandPreparation

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {f g : ℝ → ℝ} {d e : ℕ} {j k : ℚ} {a b c : ℝ}

open RayHeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma fibre_scalar {F : ℝ × ℝ → ℝ} (h : (field one).known F) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), one.known (fun r => F (x,r)) := by
  obtain ⟨G,hg,he⟩ := field_model h
  filter_upwards [eventually_curry_iff.mp he] with x hx
  exact one.congr (known_fibre hg x) (EventuallyEq.symm hx)

lemma fibre_tuple {p : ℝ × ℝ → E} (hp : (field one).Tuple p) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), one.Tuple (fun r => p (x,r)) := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h (i : Fin (Module.finrank ℝ E)) := fibre_scalar
    (hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
  filter_upwards [eventually_all.mpr h] with x hx
  have he : one.Tuple (fun r => L (p (x,r))) := one.pi hx
  simpa using he.linear L.symm.toContinuousLinearMap

lemma one_limit {p : ℝ → E} (hp : one.Tuple p) {s : Set E} (hs : IsCompact s)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), p r ∈ s) :
    ∃ b ∈ s, Tendsto p (𝓝[>] 0) (𝓝 b) := by
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨b,hb,ht⟩ := hs.ultrafilter_le_nhds (u.map p)
    (le_principal_iff.mpr (h.filter_mono hu))
  change Tendsto p (u : Filter ℝ) (𝓝 b) at ht
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : Tendsto (L ∘ p) (𝓝[>] 0) (𝓝 (L b)) :=
    tendsto_pi_nhds.mpr fun i => one.finite_limit hu
      (hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
      (tendsto_pi_nhds.mp ((L.continuous.tendsto _).comp ht) i)
  exact ⟨b,hb,by simpa [Function.comp_def] using (L.symm.continuous.tendsto _).comp he⟩

lemma scalar_reparam (hf : one.known f) (h : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), f (t^d) = g t := by
  let u := fun r => if r = 0 then 0 else f r-a
  have he : (fun r => f r-a) =ᶠ[𝓝[>] 0] u :=
    eventually_mem_nhdsWithin.mono fun _ hp => (ite_eq_right (show (0:ℝ) < _ from hp).ne').symm
  have ht : Tendsto u (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun r => f r-a) (𝓝[>] 0) (𝓝 0) by simpa using h.sub_const a).congr' he
  obtain ⟨d,g,hg⟩ := Puiseux.of_known (one.congr (one.sub hf (one.const a)) he) ht (by simp [u])
  refine ⟨d,hg.pos,_,hg.analytic.fun_add (analyticAt_const (v := a)),by simp [hg.zero],?_⟩
  filter_upwards [hg.eq,(powers hg.pos).eventually he] with t ht ht'
  exact (sub_add_cancel (f (t^d)) a).symm.trans (congrArg (·+a) (ht'.trans ht))

lemma tuple_reparam {p : ℝ → E} (hp : one.Tuple p) {b : E} (ht : Tendsto p (𝓝[>] 0) (𝓝 b)) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧ g 0 = b ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), p (t^d) = g t := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  choose d hd g hg hg' he using fun i => scalar_reparam
    (hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
    (tendsto_pi_nhds.mp ((L.continuous.tendsto _).comp ht) i)
  let n := ∏ i, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => hd i
  have hh (i) : ∃ m, 0 < m ∧ n = m*d i := by
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨m,Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < d i*m),hm.trans (Nat.mul_comm _ _)⟩
  choose m hm hm' using hh
  let v := fun t : ℝ => fun i => g i (t^(m i))
  have hv : AnalyticAt ℝ v 0 := AnalyticAt.pi fun i =>
    (hg i).comp_of_eq (analyticAt_id.fun_pow _) (zero_pow (hm i).ne')
  have hv' : v 0 = L b := funext fun i => (congrArg (g i) (zero_pow (hm i).ne')).trans (hg' i)
  refine ⟨n,hn,L.symm ∘ v,(L.symm.toContinuousLinearMap.analyticAt _).comp hv,
    by simp [hv'],?_⟩
  filter_upwards [eventually_all.mpr fun i => (powers (hm i)).eventually (he i)] with t ht
  apply L.injective
  rw [Function.comp_apply,L.apply_symm_apply]
  funext i
  rw [hm' i,pow_mul]
  exact ht i

end Tame.Radius
end STLC3
