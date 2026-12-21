/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScalarChoice

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

universe u
variable {α : Type u} {l : Filter α} {K : Base l}

lemma Base.pi {ι : Type} [Fintype ι] {a : α → ι → ℝ} (K : Base l)
    (h : ∀ i, K.known (fun x => a x i)) : K.Tuple a := by
  classical
  intro L
  let s := fun i => ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
  apply K.congr (K.sum Finset.univ (a := fun i x => L (s i (a x i)))
    (fun i => (K.tuple_scalar (h i)) (L.comp (s i))))
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [← map_sum]
  congr 1
  ext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single _ _

def VectorTest (K : Base l) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : α → E → Prop) :=
  ∀ ⦃β : Type u⦄ ⦃g : Filter β⦄ (L : Base g) ⦃e : β → α⦄, Tendsto e g l →
    (∀ ⦃a⦄, K.known a → L.known (fun x => a (e x))) →
    ∀ ⦃b⦄, L.Tuple b → Fixed g (fun x => P (e x) (b x))

namespace VectorTest

lemma fin (n : ℕ) {P : α → (Fin n → ℝ) → Prop}
    (h : VectorTest K P) (hu : ∃ᶠ x in l, ∃ y, P x y) :
    ∃ a, K.Tuple a ∧ ∀ᶠ x in l, P x (a x) := by
  induction n generalizing α with
  | zero =>
    refine ⟨fun _ => 0,K.tuple_const _,?_⟩
    obtain ⟨u,hl,ht⟩ := ultra hu
    apply (h K tendsto_id (fun _ hh => hh) (K.tuple_const 0)).holds hl
    filter_upwards [ht] with x hx
    obtain ⟨y,hy⟩ := hx
    exact (Subsingleton.elim y (0 : Fin 0 → ℝ)) ▸ hy
  | succ n ih =>
    let R := fun (x : α) (r : ℝ) (y : Fin n → ℝ) => P x (Fin.cons r y)
    have hb {β : Type u} {g : Filter β} (L : Base g) {e : β → α} (he : Tendsto e g l)
        (hL : ∀ ⦃a⦄, K.known a → L.known (fun x => a (e x))) {r : β → ℝ} (hr : L.known r) :
        VectorTest L (fun x => R (e x) (r x)) := by
      intro γ j M d hd hM y hy
      apply h M (he.comp hd) (fun _ ha => hM (hL ha)) (b := fun x => Fin.cons (r (d x)) (y x))
      apply M.pi
      intro i
      cases i using Fin.cases with
      | zero => simpa using hM hr
      | succ i => simpa using hy (ContinuousLinearMap.proj i)
    have hs : FibreTest K (fun x r => ∃ y, R x r y) := by
      intro β g L e he hL r hr
      by_cases hh : ∃ᶠ x in g, ∃ y, R (e x) (r x) y
      · obtain ⟨a,_,ha⟩ := ih (hb L he hL hr) hh
        exact ⟨True,ha.mono fun _ hx => propext (iff_true_intro ⟨_,hx⟩)⟩
      exact ⟨False,(not_frequently.mp hh).mono fun _ hx => propext (iff_false_intro hx)⟩
    obtain ⟨r,hr,hr'⟩ := hs.choose (hu.mono fun x hx => by
      obtain ⟨y,hy⟩ := hx
      exact ⟨y 0,Fin.tail y,by simpa [R] using hy⟩)
    let := K.proper
    obtain ⟨a,ha,hh⟩ := ih (hb K tendsto_id (fun _ hx => hx) hr) hr'.frequently
    refine ⟨fun x => Fin.cons (r x) (a x),K.pi ?_,hh⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using hr
    | succ i => simpa using ha (ContinuousLinearMap.proj i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : α → E → Prop}

theorem choose (h : VectorTest K P) (hu : ∃ᶠ x in l, ∃ y, P x y) :
    ∃ a, K.Tuple a ∧ ∀ᶠ x in l, P x (a x) := by
  let j : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have ht : VectorTest K (fun x y => P x (j.symm y)) :=
    fun _ _ L _ he hL _ hb => h L he hL (hb.linear j.symm.toContinuousLinearMap)
  obtain ⟨a,ha,he⟩ := fin _ ht (hu.mono fun x hx => by
    obtain ⟨y,hy⟩ := hx
    exact ⟨j y,by simpa using hy⟩)
  exact ⟨_,ha.linear j.symm.toContinuousLinearMap,he⟩

lemma fixed (h : VectorTest K P) : Fixed l (fun x => ∃ y, P x y) := by
  by_cases he : ∃ᶠ x in l, ∃ y, P x y
  · obtain ⟨a,_,ha⟩ := h.choose he
    exact ⟨True,ha.mono fun _ hx => propext (iff_true_intro ⟨_,hx⟩)⟩
  exact ⟨False,(not_frequently.mp he).mono fun _ hx => propext (iff_false_intro hx)⟩

end VectorTest
end Tame
end STLC3
