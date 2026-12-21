/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Fibre

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s S : Set A} {x : A → E} {P Q : Data A E → Prop} {U V : Set (Data A E)}

/-- The change of time t ↦ tⁿ is common to the selected parameters.
The limiting values must remain in the specified neighbourhood. -/
def Selection (s : Set A) (P : Data A E → Prop) (U : Set (Data A E)) :=
  ∃ (T : Set A) (n : ℕ) (γ : A × ℝ → E), T ⊆ s ∧ Large T ∧ 0 < n ∧
    ∀ p ∈ T, AnalyticAt ℝ γ (p,0) ∧ ((p,γ (p,0)),0) ∈ U ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), P ((p,γ (p,t)),t^n)

lemma Selection.imp (h : Selection s P U) (hs : s ⊆ S) (hu : U ⊆ V)
    (he : ∀ z, P z → Q z) : Selection S Q V := by
  obtain ⟨T,n,γ,ht,hl,hn,hγ⟩ := h
  refine ⟨T,n,γ,ht.trans hs,hl,hn,fun p hp => ?_⟩
  exact ⟨(hγ p hp).1,hu (hγ p hp).2.1,(hγ p hp).2.2.mono (fun _ ht => he _ ht)⟩

def Selects (A E : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ (ι : Type) [Finite ι] (f : ι → Data A E → ℝ) (σ : ι → SignType)
    (s : Set A) (x : A → E) (U : Set (Data A E)), Large s →
    (∀ p ∈ s, U ∈ 𝓝 ((p,x p),(0:ℝ)) ∧ (∀ i, AnalyticAt ℝ (f i) ((p,x p),0)) ∧
      ∃ᶠ z in fibre p (x p), ∀ i, SignType.sign (f i z) = σ i) →
    Selection s (fun z => ∀ i, SignType.sign (f i z) = σ i) U

namespace Selects

lemma trivial [Subsingleton E] : Selects A E := by
  intro ι _ f σ s x U hs h
  refine ⟨s,1,fun _ => 0,Subset.rfl,hs,one_pos,?_⟩
  intro p hp
  obtain ⟨hU,hf,he⟩ := h p hp
  rw [Subsingleton.elim (x p) 0] at hU hf he
  refine ⟨analyticAt_const,mem_of_mem_nhds hU,eventually_all.mpr ?_⟩
  intro i
  have ha : AnalyticAt ℝ (fun t : ℝ => ((p,(0:E)),t)) 0 :=
    analyticAt_const.prod analyticAt_id
  obtain ⟨c,hc⟩ := Sturm.stable_positive _ ((hf i).comp_of_eq ha rfl)
  have hh : ∀ᶠ z in fibre p (0:E), SignType.sign (f i z) = c := by
    apply eventually_map.mpr
    filter_upwards [tendsto_snd.eventually hc] with z hz
    rw [Subsingleton.elim z.1 0]
    exact hz
  obtain ⟨z,hz,hz'⟩ := (he.and_eventually hh).exists
  filter_upwards [hc] with t ht
  rw [pow_one]
  exact ht.trans (hz'.symm.trans (hz i))

/-- Apply the induction hypothesis to a finite collection of projected
sign tests, translated back to the original coordinates. -/
lemma of_tests (h : Selects A E) {u : Ultrafilter (Data A E)} {b : Data A E}
    (hs : (u : Filter _) ≤ fibres s x) (hb : (u : Filter _) ≤ 𝓝 b) (hU : U ∈ 𝓝 b)
    (he : ∀ᶠ z in Sturm.tests (u.map (fun z => z-b)), P (z+b)) : Selection s P U := by
  obtain ⟨ι,hi,f,σ,hf,hu,ht⟩ := he
  let g := fun i z => f i (z-b)
  have hg (i : ι) : AnalyticAt ℝ (g i) b :=
    (hf i).comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self b)
  have hg' := eventually_all.mpr (fun i => (hg i).eventually_analyticAt)
  obtain ⟨W,hW,hw,hw'⟩ := exists_mem_nhds_isClosed_subset (inter_mem
    (show interior U ∈ 𝓝 b from interior_mem_nhds.mpr hU) hg')
  rw [Ultrafilter.coe_map,eventually_map] at hu
  have hl := fibres_iff.mp ((hu.and ((eventually_mem_set.mpr hW).filter_mono hb)).frequently.filter_mono hs)
  apply Selection.imp (h ι g σ _ x U hl ?_) (fun _ hp => hp.1) Subset.rfl
  · intro z hz
    have hy := ht (z-b) hz
    simpa using hy
  intro p hp
  have h₀ : ((p,x p),0) ∈ W := hw.closure_eq ▸
    (((hp.2.mono (fun _ h => h.2)).filter_mono (fibre_le _ _)).mem_closure)
  have hh := hw' h₀
  exact ⟨mem_interior_iff_mem_nhds.mp hh.1,hh.2,hp.2.mono (fun _ h => h.1)⟩

end Selects
end Param
end STLC3
