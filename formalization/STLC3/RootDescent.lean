/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootData

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open TopologicalSpace

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [SecondCountableTopology A] {f : Point A → ℝ} {u : A → ℝ → ℝ} {s : Set A} {k : ℕ}

lemma root_regular (hs : Large s) (h : ∀ p ∈ s, RootData 0 f u p) : Interpolates s u := by
  obtain ⟨a,ha⟩ := hs.graph (fun p => u p 0)
  have h₀ := h a ha.mem
  obtain ⟨w,hw,_,he⟩ := simple h₀.analytic h₀.eq.self_of_nhds h₀.regular
  let B := fun z : A × ℝ => ((z.1,(0:ℝ)),z.2)
  have hb : Tendsto B (𝓝 (a,u a 0)) (𝓝 ((a,0),u a 0)) :=
    (show ContinuousAt B (a,u a 0) by unfold B; fun_prop).tendsto
  have hl := ha.retain (hb.eventually
    (((continuousAt_fst (p := ((a,0),u a 0))).tendsto.eventually hw.eventually_analyticAt).and
      he.eventually_nhds))
  refine ⟨_,w,?_,hl,?_⟩
  · exact fun _ hp => hp.1
  intro p hp
  have hr := h p hp.1
  refine ⟨hp.2.1,?_⟩
  filter_upwards [hr.along.continuousAt.tendsto.eventually hp.2.2,hr.eq] with t ht ht'
  exact ht ht'

omit [CompleteSpace A] in
theorem root_divide (hs : Large s) (h : ∀ p ∈ s, RootData (k+1) f u p)
    (hz : ∀ p ∈ s, ∀ᶠ y in 𝓝 (u p 0), f ((p,0),y) = 0) :
    ∃ (T : Set A) (g : Point A → ℝ), T ⊆ s ∧ Large T ∧ ∀ p ∈ T, RootData k g u p := by
  obtain ⟨a,ha⟩ := hs.graph (fun p => u p 0)
  let B := fun z : A × ℝ => ((z.1,(0:ℝ)),z.2)
  have hb : AnalyticAt ℝ B (a,u a 0) :=
    ((analytic_fst _).prod analyticAt_const).prod (analytic_snd _)
  have hz' := ha.zero ((h a ha.mem).analytic.comp (f := B) (x := (a,u a 0)) hb) hz
  obtain ⟨g,hg,he⟩ := time_divide (h a ha.mem).analytic hz'
  have hl := ha.retain (hb.continuousAt.tendsto.eventually
    (hg.eventually_analyticAt.and he.eventually_nhds))
  refine ⟨_,g,?_,hl,?_⟩
  · exact fun _ hp => hp.1
  exact fun p hp => (h p hp.1).decrease hp.2.1 hp.2.2

theorem root_center (hs : Large s) (h : ∀ p ∈ s, RootData (k+1) f u p)
    (hz : ∀ p ∈ s, ¬∀ᶠ y in 𝓝 (u p 0), f ((p,0),y) = 0) :
    ∃ (T : Set A) (c : A → ℝ), T ⊆ s ∧ Large T ∧
      ∀ p ∈ T, AnalyticAt ℝ c p ∧ c p = u p 0 ∧ ∀ᶠ q in 𝓝 p, f ((q,0),c q) = 0 := by
  let B := fun z : A × ℝ => ((z.1,(0:ℝ)),z.2)
  have hb (z : A × ℝ) : AnalyticAt ℝ B z :=
    ((analytic_fst _).prod analyticAt_const).prod (analytic_snd _)
  obtain ⟨T,c,ht,hl,he⟩ := center (f := f ∘ B) (x := fun p => u p 0) hs (fun p hp =>
    ⟨(h p hp).analytic.comp (f := B) (x := (p,u p 0)) (hb _),(h p hp).eq.self_of_nhds,hz p hp⟩)
  obtain ⟨a,ha,hd,hlarge⟩ := hl.point
  have h₀ : AnalyticAt ℝ (fun p => f ((p,0),c p)) a :=
    (h a (ht ha)).analytic.comp_of_eq (f := fun p => ((p,0),c p))
      ((analyticAt_id.prod analyticAt_const).prod (he a ha).1) (by rw [(he a ha).2])
  have he' := analytic_zero hd h₀ (fun p hp => by rw [(he p hp).2]; exact (h p (ht hp)).eq.self_of_nhds)
  refine ⟨_,c,?_,hlarge _ he'.eventually_nhds,?_⟩
  · exact fun _ hp => ht hp.1
  exact fun p hp => ⟨(he p hp.1).1,(he p hp.1).2,hp.2⟩

end Param
end STLC3
