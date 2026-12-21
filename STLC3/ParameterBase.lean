/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelativeChange
public import STLC3.HeightTame

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α ι : Type} {l : Filter α} {u : Ultrafilter α}
    {x : α → E} {t : α → ℝ} {f : E → ℝ}

def SignStable (l : Filter α) (a : α → ℝ) :=
  (∀ᶠ x in l, a x = 0) ∨ (∀ᶠ x in l, a x < 0) ∨ (∀ᶠ x in l, 0 < a x)

lemma SignStable.congr {a b : α → ℝ} (h : SignStable l a) (he : a =ᶠ[l] b) : SignStable l b :=
  h.imp (fun h => he.symm.trans h) (fun h => h.imp
    (fun h => (h.and he).mono fun _ h => h.2.symm.trans_lt h.1)
    (fun h => (h.and he).mono fun _ h => h.1.trans_eq h.2))

lemma stable_change (u : Ultrafilter α) (b : ι → α → ℝ) (i : ι) :
    SignStable (changes u b) (fun p => b i p.2) := by
  have hh := close_at u b one_pos i
  rcases (Base.total u).sign (f := b i) trivial with h|h|h
  · left
    filter_upwards [hh,(first u b).eventually h] with p he ht
    rw [ht] at he
    exact he.zero
  · right; left
    filter_upwards [hh,(first u b).eventually h] with p he ht
    obtain ⟨w,hw,he⟩ := he
    rw [he]
    exact mul_neg_of_neg_of_pos ht (by rw [add_comm]; exact neg_lt_iff_pos_add.mp (abs_lt.mp hw).1)
  right; right
  filter_upwards [hh,(first u b).eventually h] with p he ht
  obtain ⟨w,hw,he⟩ := he
  rw [he]
  exact mul_pos ht (by rw [add_comm]; exact neg_lt_iff_pos_add.mp (abs_lt.mp hw).1)

/-- Functions depending only on the parameter tuple. -/
def parameterBase (x : α → E) [NeBot l]
    (h : ∀ f : E → ℝ, Func f → SignStable l (f ∘ x)) : Base l where
  proper := inferInstance
  known a := ∃ f : E → ℝ, Func f ∧ f ∘ x =ᶠ[l] a
  congr := by
    rintro _ _ ⟨f,hf,he⟩ hx
    exact ⟨f,hf,he.trans hx⟩
  const a := ⟨_,Func.const a,EventuallyEq.rfl⟩
  add := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    exact ⟨_,hf.add hg,he.add hh⟩
  mul := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    exact ⟨_,hf.mul hg,he.mul hh⟩
  inv := by
    rintro _ ⟨f,hf,he⟩
    exact ⟨_,hf.inv,he.inv⟩
  root := by
    rintro a n hn ⟨f,hf,he⟩ hp
    refine ⟨_,(RayHeight.root_func hn).comp hf,?_⟩
    filter_upwards [he,hp] with z he hp
    change RayHeight.root n |(f ∘ x) z| = _
    rw [he,abs_of_pos hp]
    rfl
  analytic := by
    intro κ _ p c F hp ht hf
    choose f hF he using hp
    have ha : Func (fun y i => f i y) :=
      fun _ _ K _ hx => K.pi fun i => (hF i K hx).scalar
    obtain ⟨G,hG,hg⟩ := analytic_germ hf
    refine ⟨_,hG.comp ha,?_⟩
    filter_upwards [eventually_all.mpr he,ht.eventually hg] with z hz h
    exact (congrArg G (show (fun i => f i (x z)) = p z from funext hz)).trans h.symm
  sign := by
    rintro _ ⟨f,hf,he⟩
    exact (h f hf).congr he

lemma parameter_tuple [NeBot l] (h : ∀ f : E → ℝ, Func f → SignStable l (f ∘ x)) :
    (parameterBase x h).Tuple x := fun L => ⟨_,Func.linear L,EventuallyEq.rfl⟩

end Tame.Preparation
end STLC3
