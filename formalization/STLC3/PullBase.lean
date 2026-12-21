/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StrictCut

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

namespace Base

variable {β : Type*} {g : Filter β} {e : β → α}

def Along (K : Base l) (g : Filter β) (e : β → α) (b : β → ℝ) :=
  ∃ a : α → ℝ, K.known a ∧ a ∘ e =ᶠ[g] b

lemma Along.pi {K : Base l} {ι : Type} [Fintype ι] {b : β → ι → ℝ} {c : ι → ℝ}
    [NeBot g] (he : Tendsto e g l) (hb : ∀ i, K.Along g e (fun x => b x i))
    (ht : Tendsto b g (𝓝 c)) :
    ∃ a : α → ι → ℝ, (∀ i, K.known (fun x => a x i)) ∧
      Tendsto a l (𝓝 c) ∧ a ∘ e =ᶠ[g] b := by
  choose a ha ha' using hb
  let u := fun x i => a i x
  have hu : u ∘ e =ᶠ[g] b := (eventually_all.mpr ha').mono fun _ hx => funext hx
  refine ⟨u,ha,?_,hu⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply K.finite_limit (L := map e g) he (ha i)
  rw [tendsto_map'_iff]
  exact tendsto_pi_nhds.mp (ht.congr' hu.symm) i

def pull (K : Base l) [NeBot g] (he : Tendsto e g l) : Base g where
  proper := inferInstance
  known := K.Along g e
  congr := by
    rintro _ _ ⟨a,ha,h⟩ hh
    exact ⟨a,ha,h.trans hh⟩
  const a := ⟨_,K.const a,EventuallyEq.rfl⟩
  add := by
    rintro _ _ ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    exact ⟨_,K.add ha hb,h.add h'⟩
  mul := by
    rintro _ _ ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    exact ⟨_,K.mul ha hb,h.mul h'⟩
  inv := by
    rintro _ ⟨a,ha,h⟩
    exact ⟨_,K.inv ha,h.inv⟩
  root := by
    rintro f n hn ⟨a,ha,h⟩ hp
    have hh : ∀ᶠ x in l, 0 < a x := by
      apply K.transfer_lt (L := map e g) he (K.const 0) ha
      exact (hp.and h).mono fun _ hx => hx.1.trans_eq hx.2.symm
    exact ⟨_,K.root hn ha hh,h.mono fun _ hx => congrArg (· ^ (n:ℝ)⁻¹) hx⟩
  analytic := by
    intro ι _ p c F hp ht hf
    obtain ⟨a,ha,ht',ha'⟩ := Along.pi he hp ht
    exact ⟨_,K.analytic ha ht' hf,ha'.mono fun _ hx => congrArg F hx⟩
  sign := by
    rintro a ⟨b,hb,h⟩
    rcases K.sign hb with hh|hh|hh
    · exact Or.inl (h.symm.trans (he.eventually hh))
    · exact Or.inr (Or.inl (((he.eventually hh).and h).mono fun _ hx =>
        hx.2.symm.trans_lt hx.1))
    exact Or.inr (Or.inr (((he.eventually hh).and h).mono fun _ hx =>
      hx.1.trans_eq hx.2))

lemma pull_known (K : Base l) [NeBot g] (he : Tendsto e g l) {a : α → ℝ} (ha : K.known a) :
    (K.pull he).known (fun x => a (e x)) := ⟨a,ha,EventuallyEq.rfl⟩

end Base
end Tame
end STLC3
