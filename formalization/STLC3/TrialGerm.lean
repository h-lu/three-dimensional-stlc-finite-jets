/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialLimit
public import STLC3.PositiveOrder

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Param

variable {m n : ℕ} {X : System m} {F : Frame} {b : ℝ≥0} {S : Set (Times n)}
    {i : Fin n → Label m} {j : Label m} {p : Times n} {Q : Set State}
    {q : Times n × ℝ → State} {g : Times n × ℝ → (Plane →L[ℝ] ℝ)}
    {t : Times n × ℝ → Times n} {l ε : Times n × ℝ → ℝ}

/-- An open parameter germ of the optimizer's necessary conditions. -/
structure TrialGerm (F : Frame) (i : Fin n → Label m) (X : System m) (j : Label m)
    (Q : Set State) (p : Times n) (q : Times n × ℝ → State)
    (g : Times n × ℝ → (Plane →L[ℝ] ℝ)) (t : Times n × ℝ → Times n)
    (l ε : Times n × ℝ → ℝ) : Prop where
  source : AnalyticAt ℝ q (p,0)
  normal : AnalyticAt ℝ g (p,0)
  duration : AnalyticAt ℝ t (p,0)
  price : AnalyticAt ℝ l (p,0)
  tolerance : AnalyticAt ℝ ε (p,0)
  zero : ε (p,0) = 0
  holds : ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → q z ∈ Q ∧
    Trial F i X j (l z) z.1 (q z) (g z) (t z) (ε z)

theorem trial_germs (hs : Large S) (hq : FiniteTest (fun x => x ∈ Q))
    (hp : ∀ ρ ∈ S, Possible F i X j b Q ρ) :
    ∃ T ⊆ S, Large T ∧ ∃ q g t l ε, ∀ p ∈ T, TrialGerm F i X j Q p q g t l ε := by
  choose! L hL using fun ρ hρ => (hp ρ hρ).limit
  have h := select_open (x := fun ρ => ((0,0,L ρ,0) : Values n))
    (P := Test F i X j Q) (U := univ) hs
    (fun ρ hρ => ⟨univ_mem,test_finite hq _ _,hL ρ hρ⟩)
  obtain ⟨T,k,γ,hT,hl,hk,hγ⟩ := h
  refine ⟨T,hT,hl,fun z => (γ z).2.1,fun z => (γ z).2.2.1,
    fun z => (γ z).2.2.2,fun z => (γ z).1,fun z => z.2^k,?_⟩
  intro p hp'
  obtain ⟨ha,_,he⟩ := hγ p hp'
  have hd := (analytic_snd _).comp ha
  exact ⟨(analytic_fst _).comp hd,(analytic_fst _).comp ((analytic_snd _).comp hd),
    (analytic_snd _).comp ((analytic_snd _).comp hd),(analytic_fst _).comp ha,
    (analytic_snd _).fun_pow k,zero_pow hk.ne',he⟩

namespace TrialGerm
variable (h : TrialGerm F i X j Q p q g t l ε)
include h

lemma line : ∀ᶠ s in 𝓝[>] (0:ℝ), Trial F i X j (l (p,s)) p (q (p,s)) (g (p,s))
    (t (p,s)) (ε (p,s)) := by
  filter_upwards [(vertical p).eventually h.holds,self_mem_nhdsWithin] with s hs hp
  exact (hs hp).2

lemma tolerance_limit : Tendsto (fun s => ε (p,s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := h.tolerance.continuousAt.tendsto
  rw [h.zero] at ht
  exact ht.comp (vertical p)

lemma source_zero : q (p,0) = 0 :=
  tendsto_nhds_unique (h.source.continuousAt.tendsto.comp (vertical p))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (h.line.mono fun _ hs => hs.source.le)
        h.tolerance_limit))

lemma price_zero : l (p,0) = 0 :=
  tendsto_nhds_unique (h.price.continuousAt.tendsto.comp (vertical p))
    (squeeze_zero' (h.line.mono fun _ hs => hs.price.1.le)
      (h.line.mono fun _ hs => hs.price.2.le) h.tolerance_limit)

lemma duration_zero : t (p,0) = 0 :=
  tendsto_nhds_unique (h.duration.continuousAt.tendsto.comp (vertical p))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (h.line.mono fun _ hs => hs.bound.le)
        h.tolerance_limit))

lemma reparam {v : Times n × ℝ → ℝ} {a : ℕ}
    (hv : AnalyticAt ℝ v (p,0)) (hv₀ : 0 < v (p,0))
    (he : ∀ᶠ z in 𝓝 (p,(0:ℝ)), l (retime v z) = z.2^a) :
    TrialGerm F i X j Q p (q ∘ retime v) (g ∘ retime v) (t ∘ retime v)
      (fun z => z.2^a) (ε ∘ retime v) := by
  have ha := retime_analytic hv
  have ht := ha.continuousAt.tendsto
  rw [retime_base] at ht
  refine ⟨h.source.comp_of_eq ha (retime_base v p),h.normal.comp_of_eq ha (retime_base v p),
    h.duration.comp_of_eq ha (retime_base v p),(analytic_snd _).fun_pow _,
    h.tolerance.comp_of_eq ha (retime_base v p),by simp [h.zero],?_⟩
  filter_upwards [ht.eventually h.holds,hv.continuousAt.eventually (lt_mem_nhds hv₀),he]
    with z hz hp he' hs
  rw [← he']
  exact hz (mul_pos hs hp)

end TrialGerm
end Times
end STLC3
