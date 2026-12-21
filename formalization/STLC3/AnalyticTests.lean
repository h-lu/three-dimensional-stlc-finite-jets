/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Samples

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

lemma ultra {α : Type*} {l : Filter α} {P : α → Prop} (h : ∃ᶠ x in l, P x) :
    ∃ u : Ultrafilter α, (u : Filter α) ≤ l ∧ ∀ᶠ x in u, P x := by
  let := frequently_iff_neBot.mp h
  exact ⟨_,(Ultrafilter.of_le _).trans inf_le_left,
    le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A filter with exactly the conclusions witnessed by finite conjunctions
of analytic signs on u. -/
def tests (u : Ultrafilter E) : Filter E where
  sets := {s | ∃ (ι : Type) (_ : Finite ι) (f : ι → E → ℝ) (σ : ι → SignType),
    (∀ i, AnalyticAt ℝ (f i) 0) ∧
    (∀ᶠ x in u, ∀ i, SignType.sign (f i x) = σ i) ∧
    ∀ x, (∀ i, SignType.sign (f i x) = σ i) → x ∈ s}
  univ_sets := ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,
    Eventually.of_forall (fun _ i => i.elim),fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨ι,hi,f,σ,hf,hu,hs⟩ h
    exact ⟨ι,hi,f,σ,hf,hu,fun x hx => h (hs x hx)⟩
  inter_sets := by
    rintro s t ⟨ι,hi,f,σ,hf,hu,hs⟩ ⟨κ,hk,g,τ,hg,hv,ht⟩
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim f g,Sum.elim σ τ,?_,?_,?_⟩
    · rintro (i|j)
      · exact hf i
      · exact hg j
    · filter_upwards [hu,hv] with x hx hy
      rintro (i|j)
      · exact hx i
      · exact hy j
    · intro x hx
      exact ⟨hs x (fun i => hx (.inl i)),ht x (fun j => hx (.inr j))⟩

lemma le_tests (u : Ultrafilter E) : (u : Filter E) ≤ tests u := by
  rintro s ⟨ι,_,f,σ,_,hu,hs⟩
  exact hu.mono hs

lemma tests_stable (u : Ultrafilter E) : Stable (tests u) := by
  intro f hf
  obtain ⟨s,hs⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ x in u, ∃ s, SignType.sign (f x) = s from
      Eventually.of_forall (fun _ => ⟨_,rfl⟩))
  exact ⟨s,Unit,inferInstance,fun _ => f,fun _ => s,fun _ => hf,hs.mono (fun _ h _ => h),
    fun _ h => h ()⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Fixed.holds {l : Filter E} {u : Ultrafilter E} {P : E → Prop} (h : Fixed l P)
    (hle : (u : Filter E) ≤ l) (hu : ∀ᶠ x in u, P x) : ∀ᶠ x in l, P x := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨x,hx,he⟩ := (hu.and (hb.filter_mono hle)).exists
  have htrue : b := he.mp hx
  exact hb.mono (fun x hx => hx.mpr htrue)

variable {ι : Type*} [Finite ι] {a b : ℝ} {g : ι → E → ℝ[X]}

/-- The base tests can be chosen to guarantee a nonzero sampling polynomial
and a root with the prescribed signs, simultaneously. -/
theorem project {u : Ultrafilter E} (hab : a < b) (hg : ∀ i, Family (g i))
    {σ : ι → SignType} (hu : ∀ᶠ x in u, ∃ y ∈ Ioo a b,
      ∀ i, SignType.sign ((g i x).eval y) = σ i) :
    ∃ p : E → ℝ[X], Family p ∧ ∀ᶠ x in tests u, p x ≠ 0 ∧
      ∃ y ∈ Ioo a b, (p x).eval y = 0 ∧ ∀ i, SignType.sign ((g i x).eval y) = σ i := by
  obtain ⟨p,hp,hs⟩ := (tests_stable u).samples a b hg
  refine ⟨p,hp,?_⟩
  filter_upwards [hs,((tests_stable u).pattern hab hg σ).holds (le_tests u) hu] with x hx he
  obtain ⟨y,hy,hy'⟩ := he
  obtain ⟨t,ht,hz,ht'⟩ := hx.2 y hy
  exact ⟨hx.1,t,ht,hz,fun i => (ht' i).trans (hy' i)⟩

end Sturm
end STLC3
