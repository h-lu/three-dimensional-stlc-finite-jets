/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TimeFactor

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

abbrev Data (A E : Type*) := (A × E) × ℝ

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set A} {x : A → E}

def Ready (f : Data A E → ℝ) (z : A × E) :=
  ∃ g : Data A E → ℝ, AnalyticAt ℝ g (z,0) ∧
    ((∀ᶠ w in 𝓝 (z,(0:ℝ)), g w = 0) ∨ ¬∀ᶠ y in 𝓝 z.2, g ((z.1,y),0) = 0) ∧
    ∀ᶠ w in 𝓝 (z,(0:ℝ)), 0 < w.2 → SignType.sign (f w) = SignType.sign (g w)

variable [SecondCountableTopology A] [SecondCountableTopology E]

/-- After removing a time power at generic parameters, the remaining
central fibre germ is nonzero unless the whole constraint vanishes. -/
theorem regularize {f : Data A E → ℝ} (hs : Large s)
    (hf : ∀ p ∈ s, AnalyticAt ℝ f ((p,x p),0)) :
    Large {p ∈ s | Ready f (p,x p)} := by
  obtain ⟨a,ha⟩ := hs.graph x
  by_cases h : ∀ᶠ w in 𝓝 ((a,x a),(0:ℝ)), f w = 0
  · have ht : ContinuousAt (fun z : A × E => (z,(0:ℝ))) (a,x a) := by fun_prop
    apply (ha.retain (ht.tendsto.eventually h.eventually_nhds)).mono
    exact fun p hp => ⟨hp.1,f,hf p hp.1,Or.inl hp.2,Eventually.of_forall (fun _ _ => rfl)⟩
  obtain ⟨n,g,hg,hn,he⟩ := time_factor (hf a ha.mem) h
  let C := fun z => g (z,(0:ℝ))
  have hB : AnalyticAt ℝ (fun z : A × E => (z,(0:ℝ))) (a,x a) :=
    analyticAt_id.prod analyticAt_const
  have hc : AnalyticAt ℝ C (a,x a) := hg.comp_of_eq hB rfl
  have hl := ha.retain ((hc.eventually_analyticAt.and (nonzero_near hc hn)).and
    (hB.continuousAt.tendsto.eventually (hg.eventually_analyticAt.and he.eventually_nhds)))
  rcases hl.split (fun p => ∀ᶠ y in 𝓝 (x p), C (p,y) = 0) with hl'|hl'
  · obtain ⟨p,hp⟩ := hl'.graph x
    exact (hp.mem.1.2.1.2 (hp.zero hp.mem.1.2.1.1 (fun _ h => h.2))).elim
  apply hl'.mono
  intro p hp
  refine ⟨hp.1.1,g,hp.1.2.2.1,Or.inr hp.2,?_⟩
  filter_upwards [hp.1.2.2.2] with w hw ht
  rw [hw,sign_mul,sign_pos (pow_pos ht n),one_mul]

omit [NormedSpace ℝ A] [SecondCountableTopology A] in
lemma Large.restrict_all {ι : Type*} [Finite ι] (hs : Large s) {P : ι → A → Prop}
    (h : ∀ i T, T ⊆ s → Large T → Large {p ∈ T | P i p}) :
    Large {p ∈ s | ∀ i, P i p} := by
  classical
  have hh (I : Finset ι) : Large {p ∈ s | ∀ i ∈ I, P i p} := by
    induction I using Finset.induction_on with
    | empty => simpa
    | @insert i t _ ih =>
      apply (h i {p ∈ s | ∀ j ∈ t, P j p} (fun _ hp => hp.1) ih).mono
      exact fun p hp => ⟨hp.1.1,by rw [Finset.forall_mem_insert]; exact ⟨hp.2,hp.1.2⟩⟩
  let := Fintype.ofFinite ι
  simpa using hh Finset.univ

lemma regularize_all {ι : Type*} [Finite ι] {f : ι → Data A E → ℝ} (hs : Large s)
    (hf : ∀ p ∈ s, ∀ i, AnalyticAt ℝ (f i) ((p,x p),0)) :
    Large {p ∈ s | ∀ i, Ready (f i) (p,x p)} :=
  hs.restrict_all fun i _ ht hl => regularize hl (fun p hp => hf p (ht hp) i)

end Param
end STLC3
