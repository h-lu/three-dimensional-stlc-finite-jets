/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParamSelection

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {a : A}
    {s : Set A} {f : A × ℝ → ℝ}

/-- A zero germ, or a pure time power times a nonvanishing joint germ. -/
def UnitForm (f : A × ℝ → ℝ) (a : A) :=
  (∀ᶠ z in 𝓝 (a,(0:ℝ)), f z = 0) ∨
    ∃ (n : ℕ) (g : A × ℝ → ℝ), AnalyticAt ℝ g (a,0) ∧ g (a,0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (a,(0:ℝ)), f z = z.2^n * g z

lemma UnitForm.fixed (h : UnitForm f a) :
    ∃ σ, ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → SignType.sign (f z) = σ := by
  rcases h with hz|⟨k,g,hg,hg₀,he⟩
  · exact ⟨0,hz.mono (fun _ h _ => sign_eq_zero_iff.mpr h)⟩
  refine ⟨SignType.sign (g (a,0)),?_⟩
  filter_upwards [he,Sturm.stable_sign hg.continuousAt.tendsto hg₀] with z hz he' ht
  rw [hz,sign_mul,sign_pos (pow_pos ht k),one_mul,he']

lemma UnitForm.stable (h : UnitForm f a) {σ : SignType}
    (he : ∃ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (f (a,t)) = σ) :
    ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → SignType.sign (f z) = σ := by
  obtain ⟨b,hb⟩ := h.fixed
  have ht : Tendsto (fun t => (a,t)) (𝓝[>] (0:ℝ)) (𝓝 (a,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨t,ht',he',hp⟩ := (he.and_eventually ((ht.eventually hb).and
    eventually_mem_nhdsWithin)).exists
  exact hb.mono (fun _ h hp' => (h hp').trans ((he' hp).symm.trans ht'))

variable [SecondCountableTopology A]

theorem unit_form (hs : Large s) (hf : ∀ p ∈ s, AnalyticAt ℝ f (p,0)) :
    Large {p ∈ s | UnitForm f p} := by
  obtain ⟨a,ha,_,hl⟩ := hs.point
  have ht : AnalyticAt ℝ (fun p : A => (p,(0:ℝ))) a := analyticAt_id.prod analyticAt_const
  by_cases hz : ∀ᶠ z in 𝓝 (a,(0:ℝ)), f z = 0
  · exact (hl _ (ht.continuousAt.tendsto.eventually hz.eventually_nhds)).mono
      (fun _ hp => ⟨hp.1,Or.inl hp.2⟩)
  obtain ⟨n,g,hg,hn,he⟩ := time_factor (hf a ha) hz
  have hc := hg.comp_of_eq ht rfl
  have hh := hl _ ((hc.eventually_analyticAt.and (nonzero_near hc hn)).and
    (ht.continuousAt.tendsto.eventually (hg.eventually_analyticAt.and he.eventually_nhds)))
  rcases hh.split (fun p => g (p,0) = 0) with hh'|hh'
  · obtain ⟨p,hp,hd,_⟩ := hh'.point
    exact (hp.1.2.1.2 (analytic_zero hd hp.1.2.1.1 (fun _ hx => hx.2))).elim
  exact hh'.mono (fun _ hp => ⟨hp.1.1,Or.inr ⟨n,g,hp.1.2.2.1,hp.2,hp.1.2.2.2⟩⟩)

theorem unit_form_all {ι : Type*} [Finite ι] {g : ι → A × ℝ → ℝ}
    (hs : Large s) (hg : ∀ p ∈ s, ∀ i, AnalyticAt ℝ (g i) (p,0)) :
    Large {p ∈ s | ∀ i, UnitForm (g i) p} :=
  hs.restrict_all (fun i _ ht hl => unit_form hl (fun p hp => hg p (ht hp) i))

end Param
end STLC3
