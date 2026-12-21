/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VectorChoice

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Semantic classes for real quantification and analytic substitution. -/
def Rel (P : E → Prop) :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ (K : Base l) ⦃x : α → E⦄, K.Tuple x →
    Fixed l (fun a => P (x a))

def Func (f : E → F) :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ (K : Base l) ⦃x : α → E⦄, K.Tuple x →
    K.Tuple (fun a => f (x a))

namespace Rel

variable {P Q : E → Prop} {R : E × F → Prop}

lemma const (p : Prop) : Rel (fun _ : E => p) := fun _ _ _ _ _ => Fixed.const _ _

lemma congr (h : Rel P) (he : ∀ x, P x ↔ Q x) : Rel Q :=
  (show P = Q from funext fun x => propext (he x)) ▸ h

lemma and (h : Rel P) (h' : Rel Q) : Rel (fun x => P x ∧ Q x) :=
  fun _ _ K _ hx => (h K hx).map₂ (h' K hx) And

lemma or (h : Rel P) (h' : Rel Q) : Rel (fun x => P x ∨ Q x) :=
  fun _ _ K _ hx => (h K hx).map₂ (h' K hx) Or

lemma imp (h : Rel P) (h' : Rel Q) : Rel (fun x => P x → Q x) :=
  fun _ _ K _ hx => (h K hx).map₂ (h' K hx) fun p q => p → q

lemma neg (h : Rel P) : Rel (fun x => ¬P x) :=
  fun _ _ K _ hx => (h K hx).map Not

lemma comp {g : G → E} (h : Rel P) (hg : Func g) : Rel (fun x => P (g x)) :=
  fun _ _ K _ hx => h K (hg K hx)

lemma all {ι : Type*} [Finite ι] {S : ι → E → Prop} (h : ∀ i, Rel (S i)) :
    Rel (fun x => ∀ i, S i x) := by
  intro α l K x hx
  choose b hb using fun i => h i K hx
  refine ⟨∀ i, b i,?_⟩
  filter_upwards [eventually_all.mpr hb] with a ha
  exact propext (forall_congr' (fun i => (ha i).to_iff))

lemma some {ι : Type*} [Finite ι] {S : ι → E → Prop} (h : ∀ i, Rel (S i)) :
    Rel (fun x => ∃ i, S i x) :=
  (all fun i => (h i).neg).neg.congr fun _ => by simp

lemma test {α : Type} {l : Filter α} {K : Base l} {x : α → E}
    (h : Rel R) (hx : K.Tuple x) : VectorTest K (fun a y => R (x a,y)) := by
  intro β g L e _ hL y hy
  have ht : L.Tuple (fun b => x (e b)) := fun M => hL (hx M)
  exact h L (ht.prod hy)

variable [FiniteDimensional ℝ F]

theorem ex (h : Rel R) : Rel (fun x => ∃ y, R (x,y)) :=
  fun _ _ _ _ hx => (h.test hx).fixed

theorem univ (h : Rel R) : Rel (fun x => ∀ y, R (x,y)) :=
  h.neg.ex.neg.congr fun _ => by simp

theorem select {α : Type} {l : Filter α} {K : Base l} {x : α → E} (h : Rel R)
    (hx : K.Tuple x) (hu : ∃ᶠ a in l, ∃ y, R (x a,y)) :
    ∃ y, K.Tuple y ∧ ∀ᶠ a in l, R (x a,y a) :=
  (h.test hx).choose hu

end Rel

namespace Func

variable {f : E → F} {g : F → G}

lemma id : Func (fun x : E => x) := fun _ _ _ _ hx => hx

lemma const (c : F) : Func (fun _ : E => c) := fun _ _ K _ _ => K.tuple_const _

lemma comp (hg : Func g) (hf : Func f) : Func (fun x => g (f x)) :=
  fun _ _ K _ hx => hg K (hf K hx)

lemma linear (L : E →L[ℝ] F) : Func L := fun _ _ _ _ hx => hx.linear L

lemma fst : Func (Prod.fst : E × F → E) := linear (ContinuousLinearMap.fst ℝ E F)
lemma snd : Func (Prod.snd : E × F → F) := linear (ContinuousLinearMap.snd ℝ E F)

lemma prod {u : E → G} (hf : Func f) (hu : Func u) : Func (fun x => (f x,u x)) :=
  fun _ _ K _ hx => (hf K hx).prod (hu K hx)

theorem of_graph [FiniteDimensional ℝ F] (h : Rel (fun z : E × F => f z.1 = z.2)) :
    Func f := by
  intro α l K x hx
  let := K.proper
  obtain ⟨y,hy,he⟩ := h.select hx (Frequently.of_forall fun a => ⟨f (x a),rfl⟩)
  exact fun L => K.congr (hy L) (he.mono fun _ ha => congrArg L ha.symm)

end Func
end Tame
end STLC3
