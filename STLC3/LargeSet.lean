/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CurveSelection
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open TopologicalSpace

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s t : Set A}

/-- Nonmeagreness allows countably many discrete choices. No
measurability hypothesis on the initial choice of witnesses is needed. -/
def Large (s : Set A) := ¬ IsMeagre s

lemma Large.mono (h : Large s) (hst : s ⊆ t) : Large t := fun ht => h (ht.mono hst)

lemma Large.exists (h : Large s) : s.Nonempty := nonempty_of_not_isMeagre h

lemma Large.choose {ι : Type*} [Countable ι] {R : A → ι → Prop}
    (h : Large s) (he : ∀ p ∈ s, ∃ i, R p i) :
    ∃ i, Large {p ∈ s | R p i} := by
  by_contra! hn
  apply h
  have hm : IsMeagre (⋃ i, {p ∈ s | R p i}) :=
    isMeagre_iUnion (fun i => not_not.mp (hn i))
  refine hm.mono fun p hp => ?_
  obtain ⟨i,hi⟩ := he p hp
  exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩

lemma Large.split (h : Large s) (P : A → Prop) :
    Large {p ∈ s | P p} ∨ Large {p ∈ s | ¬ P p} := by
  by_contra! hn
  apply h
  have ha : IsMeagre {p ∈ s | P p} := not_not.mp hn.1
  have hb : IsMeagre {p ∈ s | ¬P p} := not_not.mp hn.2
  exact (ha.union hb).mono fun p hp => (em (P p)).imp (And.intro hp) (And.intro hp)

lemma open_large [BaireSpace A] (hs : IsOpen s) (hne : s.Nonempty) : Large s :=
  not_isMeagre_of_isOpen hs hne

/-- A point of a graph with no regularity assumed of the graphing
map. Every open restriction around its value retains many parameters
and their closure contains a neighbourhood of the parameter. -/
structure Generic (s : Set A) (f : A → B) (p : A) : Prop where
  mem : p ∈ s
  large : ∀ U ∈ 𝓝 (f p), Large (s ∩ f ⁻¹' U)
  dense : ∀ U ∈ 𝓝 (f p), closure (s ∩ f ⁻¹' U) ∈ 𝓝 p

lemma Large.generic [SecondCountableTopology B] (h : Large s) (f : A → B) :
    ∃ p, Generic s f p := by
  classical
  let S := fun U : Set B => s ∩ f ⁻¹' U
  let D := fun U : Set B => {p ∈ S U | ¬Large (S U) ∨ closure (S U) ∉ 𝓝 p}
  have hm (U : Set B) : IsMeagre (D U) := by
    by_cases hu : Large (S U)
    · apply IsNowhereDense.isMeagre
      refine isNowhereDense_iff_forall_notMem_nhds.mpr fun p hp he => ?_
      exact (hp.2.resolve_left (not_not.mpr hu))
        (mem_of_superset he (closure_mono (fun _ hy => hy.1)))
    exact (show IsMeagre (S U) from not_not.mp hu).mono (fun _ hp => hp.1)
  have ha := isMeagre_biUnion (countable_countableBasis B) (f := D) (fun i _ => hm i)
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (show ¬s ⊆ ⋃ i ∈ countableBasis B, D i from
    fun he => h (ha.mono he))
  have hh (U : Set B) (hu : U ∈ 𝓝 (f p)) : Large (S U) ∧ closure (S U) ∈ 𝓝 p := by
    obtain ⟨V,hv,hv',hv''⟩ := (isBasis_countableBasis B).mem_nhds_iff.mp hu
    have hn : p ∉ D V := fun hd => hp' (mem_biUnion hv hd)
    have hr : ¬ (¬Large (S V) ∨ closure (S V) ∉ 𝓝 p) := fun h' => hn ⟨⟨hp,hv'⟩,h'⟩
    have hs : S V ⊆ S U := Set.inter_subset_inter_right s (preimage_mono hv'')
    exact ⟨(not_not.mp (not_or.mp hr).1).mono hs,
      mem_of_superset (not_not.mp (not_or.mp hr).2) (closure_mono hs)⟩
  exact ⟨p,hp,fun U hu => (hh U hu).1,fun U hu => (hh U hu).2⟩

lemma Large.point [SecondCountableTopology A] (hs : Large s) :
    ∃ p ∈ s, closure s ∈ 𝓝 p ∧ ∀ U ∈ 𝓝 p, Large (s ∩ U) := by
  obtain ⟨p,hp⟩ := hs.generic id
  exact ⟨p,hp.mem,mem_of_superset (hp.dense univ univ_mem)
    (closure_mono inter_subset_left),hp.large⟩

end Param
end STLC3
