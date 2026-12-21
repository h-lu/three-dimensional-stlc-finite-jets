/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Laurent

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

/-- Any ultrafilter decides order, so no restriction on coefficients is
needed when proving finiteness of a set of possible exponents. -/
def Base.total (u : Ultrafilter α) : Base (u : Filter α) where
  proper := inferInstance
  known _ := True
  congr _ _ := trivial
  const _ := trivial
  add _ _ := trivial
  mul _ _ := trivial
  inv _ := trivial
  root _ _ _ := trivial
  analytic _ _ _ := trivial
  sign := by
    intro f _
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun a =>
      eq_or_ne (f a) 0) with h|h
    · exact Or.inl h
    exact Or.inr (Ultrafilter.eventually_or.mp (h.mono fun _ hx => hx.lt_or_gt))

lemma finite_witness {β : Type*} {P : β → α → Prop}
    (h : ∀ u : Ultrafilter α, ∃ i, ∀ᶠ a in u, P i a) :
    ∃ s : Finset β, ∀ a, ∃ i ∈ s, P i a := by
  classical
  by_contra! hh
  choose a ha using hh
  let u := Ultrafilter.of (atTop : Filter (Finset β))
  obtain ⟨i,hi⟩ := h (u.map a)
  have hm : ∀ᶠ s : Finset β in u, ({i} : Finset β) ⊆ s :=
    (eventually_ge_atTop ({i} : Finset β)).filter_mono (Ultrafilter.of_le _)
  rw [Ultrafilter.coe_map,eventually_map] at hi
  obtain ⟨s,hs,hs'⟩ := (hi.and hm).exists
  exact ha s i (hs' (Finset.mem_singleton_self _)) hs

namespace Radius

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℝ}

lemma fibres (hf : Func f) (u : Ultrafilter E) :
    ∃ d k, ∀ᶠ x in u, Vanishes (fun r => f (x,r)) ∨ Laurent (fun r => f (x,r)) d k := by
  let K := Base.total u
  have hx : K.Tuple id := fun _ => trivial
  have hr := (field K).tuple_scalar (radius K)
  have hh := (hf (field K) ((param hx).prod hr)).scalar
  rcases ramified (f := f) hh with h₀|⟨d,k,h⟩
  · exact ⟨1,0,(eventually_curry_iff.mp h₀).mono fun _ hx => Or.inl hx⟩
  exact ⟨d,k,h.laurent.mono fun _ hx => Or.inr hx⟩

lemma finite_orders (hf : Func f) :
    ∃ s : Finset (ℕ × ℤ), ∀ x, Vanishes (fun r => f (x,r)) ∨
      ∃ j ∈ s, Laurent (fun r => f (x,r)) j.1 j.2 := by
  obtain ⟨s,hs⟩ := finite_witness (P := fun j : ℕ × ℤ => fun x =>
    Vanishes (fun r => f (x,r)) ∨ Laurent (fun r => f (x,r)) j.1 j.2) (fun u => by
      obtain ⟨d,k,h⟩ := fibres hf u
      exact ⟨(d,k),h⟩)
  refine ⟨s,fun x => ?_⟩
  obtain ⟨j,hj,hj'⟩ := hs x
  exact hj'.imp_right fun hh => ⟨_,hj,hh⟩

/-- One denominator and a finite set of leading integer numerators,
on the full parameter space including fibres with zero germ. -/
theorem uniform (hf : Func f) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Finset ℤ, ∀ x, Vanishes (fun r => f (x,r)) ∨
      ∃ k ∈ s, Laurent (fun r => f (x,r)) d k := by
  obtain ⟨s,hs⟩ := finite_orders hf
  let m := fun j : ℕ × ℤ => max j.1 1
  let d := ∏ j ∈ s, m j
  have hd : 0 < d := Finset.prod_pos fun _ _ => lt_max_of_lt_right one_pos
  let n := fun j : ℕ × ℤ => ((d/j.1:ℕ):ℤ)*j.2
  refine ⟨d,hd,s.image n,fun x => (hs x).imp_right ?_⟩
  rintro ⟨j,hj,h⟩
  have he : j.1 ∣ d := by
    have he := Finset.dvd_prod_of_mem m hj
    rwa [show m j = j.1 from max_eq_left h.1] at he
  have hh := h.reindex (Nat.div_pos (Nat.le_of_dvd hd he) h.1)
  rw [Nat.mul_div_cancel' he] at hh
  exact ⟨_,Finset.mem_image_of_mem n hj,hh⟩


theorem uniform_list {ι : Type*} [Fintype ι] {F : ι → E × ℝ → ℝ} (hf : ∀ i, Func (F i)) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Finset ℤ, ∀ i x, Vanishes (fun r => F i (x,r)) ∨
      ∃ k ∈ s, Laurent (fun r => F i (x,r)) d k := by
  choose m hm s hs using fun i => uniform (hf i)
  let d := ∏ i, m i
  have hd : 0 < d := Finset.prod_pos fun i _ => hm i
  let n := fun i k => ((d/m i:ℕ):ℤ)*k
  refine ⟨d,hd,Finset.univ.biUnion (fun i => (s i).image (n i)),?_⟩
  intro i x
  refine (hs i x).imp_right ?_
  rintro ⟨k,hk,h⟩
  have he : m i ∣ d := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have hh := h.reindex (Nat.div_pos (Nat.le_of_dvd hd he) (hm i))
  rw [Nat.mul_div_cancel' he] at hh
  exact ⟨n i k,Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem (n i) hk⟩,hh⟩
end Radius
end Tame
end STLC3
