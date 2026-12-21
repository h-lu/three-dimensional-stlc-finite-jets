/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι : Type} {u : Ultrafilter α}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : α × ℝ → E} {H : α → ℝ × ℝ → ℝ} {B : E × ℝ → ℝ}
    {G : ι → (E × ℝ) × ℝ → ℝ}

abbrev Grid (α : Type) := Sample α ℝ

def observe (H : α → ℝ × ℝ → ℝ) (x : Grid α) := H x.1.1 (x.1.2,x.2)

def localize (H : α → ℝ × ℝ → ℝ) (z : Grid α × ℝ) :=
  H z.1.1.1 (z.1.1.2 + z.2,z.1.2)

def graph (p : α × ℝ → E) (B : E × ℝ → ℝ) (i : α) (z : ℝ × ℝ) :=
  B (p (i,z.2),z.1)

lemma graph_tame (hp : ∀ i, Func (fun r => p (i,r))) (hb : Func B) (i : α) :
    Func (graph p B i) := hb.comp (((hp i).comp Func.snd).prod Func.fst)

lemma stable_family (u : Ultrafilter α) (hH : ∀ i, Func (H i)) :
    ∀ᶠ i in Centres u, Stable tiny (fibre (localize H) i) :=
  tower_iff.mpr (Eventually.of_forall fun i => stable_interval (hH i))

lemma stable_gap (u : Ultrafilter α) (hp : ∀ i, Func (fun r => p (i,r)))
    (hH : ∀ i, Func (H i)) (hb : Func B) :
    ∀ᶠ i in Centres u, Stable tiny
      (fibre (fun z => localize H z - position p B z) i) :=
  stable_family (H := fun i z => H i z - graph p B i z) u
    (fun i => (hH i).sub (graph_tame hp hb i))

/-- A version of the rectangle estimate for use in exclusion arguments.
All displayed bounds on the time interval precede the radius. -/
structure HeightBox (u : Ultrafilter α) (p : α × ℝ → E) (H : α → ℝ × ℝ → ℝ)
    (G : ι → (E × ℝ) × ℝ → ℝ) (B : E × ℝ → ℝ) : Prop where
  regular : Func B
  closest : ∀ᶠ i in tower (Centres u) tiny, |gap p (observe H) B i| ≤ |observe H i|
  base : CommonForm (Centres u) tiny (position p B)
  values : ∀ j, CommonForm (Centres u) tiny (G j ∘ cell p (observe H) B)
  relative : ∀ᶠ i in Centres u, Stable tiny
      (fibre (fun z => localize H z - position p B z) i)

lemma HeightBox.estimate (h : HeightBox u p H G B) :
    ∀ᶠ i in Centres u, ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in box tiny ℝ,
      |fibre (localize H) i z - fibre (position p B) i z| +
      |dot (fibre (fun z => localize H z - position p B z) i) z| ≤
        L * |gap p (observe H) B (i,z.1)| := by
  filter_upwards [h.relative] with i hi
  obtain ⟨L,hL,he⟩ := hi.estimate
  refine ⟨L,hL,?_⟩
  simpa only [fibre,localize,position,centre,param,gap,observe,add_zero] using he

theorem height_box [Fintype ι] (u : Ultrafilter α) (hp : ∀ i, Func (fun r => p (i,r)))
    (hH : ∀ i, Func (H i)) (hg : ∀ j, Func (G j)) :
    ∃ B, HeightBox u p H G B := by
  obtain ⟨B,hB,h₀,hp',hg'⟩ := rectangle u tiny p (observe H) hg
  exact ⟨B,hB,h₀,hp',hg',stable_gap u hp hH hB⟩

end Tame.Preparation
end STLC3
