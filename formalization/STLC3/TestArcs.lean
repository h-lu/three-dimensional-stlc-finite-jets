/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SignPreparation

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def ArcThrough (P : E → Prop) : Prop :=
  ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), P (γ t)

lemma ArcThrough.map {P : E → Prop} {Q : H → Prop} {f : E → H}
    (h : ArcThrough P) (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0)
    (he : ∀ᶠ x in 𝓝 (0:E), P x → Q (f x)) : ArcThrough Q := by
  obtain ⟨γ,hγ,hγ₀,hp⟩ := h
  have ht := hγ.continuousAt.tendsto
  rw [hγ₀] at ht
  refine ⟨f ∘ γ,(show AnalyticAt ℝ f (γ 0) by rwa [hγ₀]).comp hγ,
    by simp [hγ₀,hf₀],?_⟩
  filter_upwards [hp,(ht.eventually he).filter_mono nhdsWithin_le_nhds] with t ht he'
  exact he' ht

lemma ArcThrough.imp {P Q : E → Prop} (h : ArcThrough P)
    (he : ∀ᶠ x in 𝓝 (0:E), P x → Q x) : ArcThrough Q :=
  h.map analyticAt_id rfl he

def Selects (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ (ι : Type) [Finite ι] (f : ι → E → ℝ) (σ : ι → SignType),
    (∀ i, AnalyticAt ℝ (f i) 0) →
    (∃ᶠ x in 𝓝 (0:E), ∀ i, SignType.sign (f i x) = σ i) →
    ArcThrough (fun x => ∀ i, SignType.sign (f i x) = σ i)

lemma Selects.of_tests {P : E → Prop} (h : Selects E) {u : Ultrafilter E}
    (hu : (u : Filter E) ≤ 𝓝 0) (he : ∀ᶠ x in tests u, P x) : ArcThrough P := by
  obtain ⟨ι,hi,f,σ,hf,hf',hs⟩ := he
  exact (h ι f σ hf (hf'.frequently.filter_mono hu)).imp (Eventually.of_forall hs)

variable {ι : Type*} [Finite ι] {g : ι → E → ℝ[X]} {σ : ι → SignType}

lemma parameter_signs {α : Type*} {u : Ultrafilter α} {r : α → ℝ}
    {γ : ℝ → E} {η : ℝ → ℝ} (hr : Tendsto r u (𝓝[>] 0))
    (hγ : AnalyticAt ℝ γ 0) (hγ₀ : γ 0 = 0) (hη : AnalyticAt ℝ η 0) (hη₀ : η 0 = 0)
    (hg : ∀ i, Family (g i))
    (he : ∀ᶠ j in u, ∀ i, SignType.sign ((g i (γ (r j))).eval (η (r j))) = σ i) :
    ArcThrough (fun z : E × ℝ => ∀ i, SignType.sign ((g i z.1).eval z.2) = σ i) := by
  refine ⟨_,hγ.prod hη,by simp [hγ₀,hη₀,Prod.zero_eq_mk],eventually_all.mpr ?_⟩
  intro i
  have hf := ((hg i).compose hγ hγ₀).evaluation hη
  obtain ⟨s,hs⟩ := stable_positive _ hf
  obtain ⟨j,hj,hs'⟩ := (he.and (hr.eventually hs)).exists
  exact hs.mono (fun t ht => ht.trans (hs'.symm.trans (hj i)))

/-- A root with a nonzero limit gives a direct radial arc on the
central fibre. A zero limit requires the ramified branch theorem. -/
theorem lift_samples {γ : ℝ → E} (hγ : AnalyticAt ℝ γ 0) (hγ₀ : γ 0 = 0)
    (hg : ∀ i, Family (g i)) (ha : ∀ i, AxisSigns (g i)) {p : E → ℝ[X]}
    (hp : Family p) (he : ∀ᶠ t in 𝓝[>] (0:ℝ), p (γ t) ≠ 0 ∧
      ∃ y ∈ Ioo (-1:ℝ) 1, (p (γ t)).eval y = 0 ∧
        ∀ i, SignType.sign ((g i (γ t)).eval y) = σ i) :
    ArcThrough (fun z : E × ℝ => ∀ i, SignType.sign ((g i z.1).eval z.2) = σ i) := by
  classical
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let R := fun t y => y ∈ Ioo (-1:ℝ) 1 ∧ (p (γ t)).eval y = 0 ∧
    ∀ i, SignType.sign ((g i (γ t)).eval y) = σ i
  let y := fun t => Classical.epsilon (R t)
  have hy : ∀ᶠ t in u, R t (y t) :=
    (he.filter_mono hu).mono (fun t ht => Classical.epsilon_spec ht.2)
  have hm : Icc (-1:ℝ) 1 ∈ (Ultrafilter.map y u : Filter ℝ) := by
    rw [Ultrafilter.coe_map,mem_map]
    exact hy.mono (fun _ ht => Ioo_subset_Icc_self ht.1)
  obtain ⟨a,_,hay⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hay
  by_cases h : a = 0
  · subst a
    have hb := (hp.compose hγ hγ₀).branch (x := id) (y := y) (l := u) hu hay
      ((he.filter_mono hu).mono (fun _ ht => ht.1)) (hy.mono (fun _ ht => ht.2.1))
    obtain ⟨n,r,η,hn,hr,hη,hη₀,hE⟩ := hb
    let f := fun t : ℝ => γ (t^n)
    have hf : AnalyticAt ℝ f 0 :=
      (show AnalyticAt ℝ γ ((0:ℝ)^n) by rwa [zero_pow hn.ne']).comp
        (x := 0) (f := fun t : ℝ => t^n) (analyticAt_id.fun_pow n)
    refine parameter_signs hr hf (by simp [f,hn.ne',hγ₀]) hη hη₀ hg ?_
    filter_upwards [hE,hy] with t ht ht'
    intro i
    unfold f
    rw [← ht.1,← ht.2]
    exact ht'.2.2 i
  · have hγ' : Tendsto γ u (𝓝 0) := by
      simpa [hγ₀] using hγ.continuousAt.tendsto.mono_left (hu.trans nhdsWithin_le_nhds)
    have ht := hγ'.prodMk_nhds (show Tendsto y u (𝓝 a) from hay)
    refine ⟨fun r => (0,r*a),analyticAt_const.prod (analyticAt_id.fun_mul analyticAt_const),
      by simp [Prod.zero_eq_mk],?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    intro i
    obtain ⟨t,ht,he⟩ := (hy.and (ht.eventually (ha i a h))).exists
    exact (he r hr).symm.trans (ht.2.2 i)


lemma Selects.polynomial (h : Selects E) (hg : ∀ i, Family (g i))
    (ha : ∀ i, AxisSigns (g i))
    (he : ∃ᶠ z in 𝓝 (0:E × ℝ), ∀ i, SignType.sign ((g i z.1).eval z.2) = σ i) :
    ArcThrough (fun z : E × ℝ => ∀ i, SignType.sign ((g i z.1).eval z.2) = σ i) := by
  have hb : ∀ᶠ z in 𝓝 (0:E × ℝ), z.2 ∈ Ioo (-1:ℝ) 1 :=
    continuousAt_snd.tendsto.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hp : ∃ᶠ x in 𝓝 (0:E), ∃ y ∈ Ioo (-1:ℝ) 1,
      ∀ i, SignType.sign ((g i x).eval y) = σ i := by
    apply (continuousAt_fst (p := (0:E × ℝ))).tendsto.frequently
    exact (he.and_eventually hb).mono (fun z hz => ⟨_,hz.2,hz.1⟩)
  obtain ⟨u,hu,hp⟩ := ultra hp
  obtain ⟨p,hp,he⟩ := project (by norm_num : (-1:ℝ) < 1) hg hp
  obtain ⟨γ,hγ,hγ₀,hg'⟩ := h.of_tests hu he
  exact lift_samples hγ hγ₀ hg ha hp hg'

theorem Selects.extend [CompleteSpace E] {f : ι → E × ℝ → ℝ} (h : Selects E)
    (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hr : ∀ i, (∀ᶠ z in 𝓝 0, f i z = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), f i (0,t) = 0)
    (he : ∃ᶠ z in 𝓝 (0:E × ℝ), ∀ i, SignType.sign (f i z) = σ i) :
    ArcThrough (fun z => ∀ i, SignType.sign (f i z) = σ i) := by
  choose g hg ha hs using fun i => prepare_sign (hf i) (hr i)
  have hh := eventually_all.mpr hs
  apply ArcThrough.imp (h.polynomial (σ := σ) hg ha ?_)
  · exact hh.mono (fun z hz he i => (hz i).trans (he i))
  · exact (he.and_eventually hh).mono (fun z hz i => (hz.2 i).symm.trans (hz.1 i))

end Sturm
end STLC3
