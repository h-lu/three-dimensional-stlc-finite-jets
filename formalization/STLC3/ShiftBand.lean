/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraNorm
public import STLC3.MeasurableChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type}


/-- All levels and columns impose scalar affine inequalities on a
single shift coefficient u. This includes zero slopes and zero tolerances. -/
structure Band (E κ : Type) where
  lo : E → ℝ
  hi : E → ℝ
  rate : κ → E → ℝ
  slope : κ → E → ℝ
  error : κ → E → ℝ

namespace Band
variable {B : Band E κ} {x : E} {C D u : ℝ}

def Fits (B : Band E κ) (x : E) (C u : ℝ) :=
  u ∈ Icc (B.lo x) (B.hi x) ∧
    ∀ i, |B.rate i x-u*B.slope i x| ≤ C*|B.error i x|

def Possible (B : Band E κ) (z : E × ℝ) := ∃ u, B.Fits z.1 z.2 u

structure Definable (B : Band E κ) : Prop where
  lo : Func B.lo
  hi : Func B.hi
  rate : ∀ i, Func (B.rate i)
  slope : ∀ i, Func (B.slope i)
  error : ∀ i, Func (B.error i)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Possible.mono (h : B.Possible (x,C)) (hc : C ≤ D) : B.Possible (x,D) := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,hu,fun i => (he i).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma closed (B : Band E κ) (x : E) (C : ℝ) : IsClosed {u | B.Fits x C u} := by
  have he : {u | B.Fits x C u} =
      Icc (B.lo x) (B.hi x) ∩ ⋂ i, {u | |B.rate i x-u*B.slope i x| ≤ C*|B.error i x|} := by
    ext; simp [Fits]
  rw [he]
  exact isClosed_Icc.inter (isClosed_iInter fun _ => isClosed_le
    (continuous_const.sub (continuous_id.mul continuous_const)).abs continuous_const)

variable [Finite κ]

lemma Definable.graph (h : B.Definable) :
    Rel (fun z : (E × ℝ) × ℝ => B.Fits z.1.1 z.1.2 z.2) := by
  have hx : Func (fun z : (E × ℝ) × ℝ => z.1.1) := Func.fst.comp Func.fst
  refine (((h.lo.comp hx).le Func.snd).and (Func.snd.le (h.hi.comp hx))).and ?_
  apply Rel.all
  intro i
  exact (((h.rate i).comp hx).sub (Func.snd.mul ((h.slope i).comp hx))).abs.le
    ((Func.snd.comp Func.fst).mul ((h.error i).comp hx).abs)

lemma Definable.possible (h : B.Definable) : Rel B.Possible := h.graph.ex

lemma Definable.choice (h : B.Definable) (C : ℝ) :
    ∃ f : E → ℝ, Func f ∧ ∀ x, B.Possible (x,C) → B.Fits x C (f x) := by
  obtain ⟨g,hg,he⟩ := h.graph.closed_choice
  exact ⟨_,hg.comp (Func.id.prod (Func.const C)),fun x hx =>
    he (x,C) hx ⟨B.lo x,fun _ hu => hu.1.1⟩ (B.closed x C)⟩

end Band
end Transport
end STLC3
