/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n k p q : ℕ} {i j a b : Fin n} {l : Fin n → κ} {r : κ}
    {P : Fin n → Fin n → Prop}

/-- No more than k exceptional transitions on any ordered list. -/
def Limited (P : Fin n → Fin n → Prop) (k : ℕ) :=
  ∀ {q : ℕ} (u v : Fin q → Fin n), (∀ a, (u a).val+1 = (v a).val) →
    (∀ a b, a < b → v a ≤ u b) → (∀ a, P (u a) (v a)) → q ≤ k

def Straight (e : Fin p → Fin n) :=
  ∀ u v, u.val+1 = v.val → (e u).val+1 = (e v).val

lemma Blocks.clean (h : Blocks univ ((k+1)*p) (Cycle l r))
    (hp : 0 < p) (hl : Limited P k) :
    ∃ a b, a ≤ b ∧ Blocks (Icc a b) p (Cycle l r) ∧
      ∀ i j : Fin n, a ≤ i → j ≤ b → i.val+1 = j.val → ¬ P i j := by
  have h' := h.group (Cycle.spans l r) hp
    (Q := fun a b => Blocks (Icc a b) p (Cycle l r)) (fun _ _ _ _ _ => id)
  obtain ⟨W,_,hw⟩ := h'
  by_contra! he
  choose u v hu hv ht hx using fun a : Fin (k+1) =>
    he _ _ (W.le _ a.isLt) (hw _ a.isLt).2
  have hl' := hl u v ht (fun a b hab =>
    (hv a).trans ((W.gap _ _ hab b.isLt).trans (hu b))) hx
  omega

lemma Blocks.cut (h : Blocks (Icc a b) k (Cycle l r)) (hab : a ≤ b) :
    ∃ (p : ℕ) (e : Fin p → Fin n), Straight e ∧ (∀ u, e u ∈ Icc a b) ∧
      Blocks univ k (Cycle (l ∘ e) r) := by
  let p := b.val-a.val+1
  let e : Fin p → Fin n := fun u => ⟨a.val+u.val,by unfold p at u; omega⟩
  have he (u : Fin p) : (e u).val = a.val+u.val := rfl
  have hm : StrictMono e := by
    intro u v huv
    rw [Fin.lt_def,he,he]
    omega
  refine ⟨p,e,fun u v huv => ?_,fun u => ?_,?_⟩
  · rw [he,he]; omega
  · rw [mem_Icc,Fin.le_def,Fin.le_def,he]
    unfold p at u
    omega
  let g : Fin n → Fin p := fun u => ⟨min (u.val-a.val) (p-1),by unfold p; omega⟩
  have hg (u : Fin n) (hu : u ∈ Icc a b) : e (g u) = u := by
    obtain ⟨ha,hb⟩ := hu
    apply Fin.ext
    rw [he]
    change a.val+min (u.val-a.val) (b.val-a.val+1-1) = u.val
    omega
  obtain ⟨W,hw,hh⟩ := h
  refine ⟨⟨g ∘ W.a,g ∘ W.b,?_,?_⟩,fun _ _ => ⟨trivial,trivial⟩,?_⟩
  · intro i hi
    rw [← hm.le_iff_le,Function.comp_apply,Function.comp_apply,hg _ (hw i hi).1,hg _ (hw i hi).2]
    exact W.le _ hi
  · intro i j hij hj
    rw [← hm.le_iff_le,Function.comp_apply,Function.comp_apply,
      hg _ (hw i (hij.trans hj)).2,hg _ (hw j hj).1]
    exact W.gap _ _ hij hj
  intro i hi
  obtain ⟨ha,hb,ht⟩ := hh i hi
  refine ⟨?_,?_,fun t => ?_⟩
  · simpa only [Function.comp_apply,hg _ (hw i hi).1] using ha
  · simpa only [Function.comp_apply,hg _ (hw i hi).2] using hb
  obtain ⟨w,⟨hl,hr⟩,heq⟩ := ht t
  have hw' := hg w ⟨(hw i hi).1.1.trans hl,hr.le.trans (hw i hi).2.2⟩
  refine ⟨g w,?_,by simpa only [Function.comp_apply,hw'] using heq⟩
  rw [mem_Ico,← hm.le_iff_le,← hm.lt_iff_lt]
  simpa only [Function.comp_apply,hw',hg _ (hw i hi).1,hg _ (hw i hi).2] using And.intro hl hr

end IntervalChain
end STLC3
