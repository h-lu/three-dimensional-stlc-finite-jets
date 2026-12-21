/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}

variable {rev : Bool} {γ : ℝ}


namespace Row
variable (R : Row)

def slide (s : ℝ) : Row where
  a t := R.a (s+t)
  f t := R.f (s+t)
  g t := R.g (s+t)
  A t := R.A (s+t)
  H t := R.H (s+t)
  lo t := R.lo (s+t)
  hi t := R.hi (s+t)
  fee := R.fee

@[simp] lemma slide_height (s t : ℝ) : deriv (R.slide s).H t = deriv R.H (s+t) :=
  deriv_comp_const_add _ _ _

@[simp] lemma slide_position (s t : ℝ) : deriv (R.slide s).A t = deriv R.A (s+t) :=
  deriv_comp_const_add _ _ _

@[simp] lemma slide_margin (s t : ℝ) : (R.slide s).margin t = R.margin (s+t) := by
  ext x
  rw [Row.margin,R.slide_height]
  rfl

@[simp] lemma slide_L (s t : ℝ) : (R.slide s).L t = R.L (s+t) := by
  rw [Row.L,Row.drive,R.slide_position]
  rfl

@[simp] lemma slide_d (s t : ℝ) : (R.slide s).d t = R.d (s+t) := by
  rw [Row.d,R.slide_margin]
  rfl

lemma slide_band (h : Band R (s+t)) : Band (R.slide s) t := by
  refine ⟨h.inside,?_,?_,?_,?_⟩
  · rw [R.slide_margin,R.slide_d]; exact h.lower
  · rw [R.slide_margin]; exact h.upper
  · rw [R.slide_margin]; exact h.left
  rw [R.slide_margin]; exact h.right

lemma slide_eligible (h : R.eligible (s+t)) : (R.slide s).eligible t := by
  rw [Row.eligible,R.slide_height]; exact h

end Row

def slid (D : β → Row) (s : ℝ) (i : β) := (D i).slide s

lemma Region.slide (h : Region V D) : ∀ᶠ s in 𝓝 (0:ℝ), Region V (slid D s) := by
  have ht : Tendsto (fun s : ℝ => (s,(0:Pair))) (𝓝 0) (𝓝 (0:Space)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [translate_pack h.height,translate_pack h.position,
    ht.eventually (translate_pack h.horizontal),ht.eventually (translate_pack h.clock),
    ht.eventually (translate_pack h.vertical)] with s hh hp ha hf hg
  refine ⟨hh,hp,?_,?_,?_⟩
  · apply ha.congr
    exact Eventually.of_forall fun z => by simp [translated,shifted,slid,Row.slide,Row.graph]
  · apply hf.congr
    exact Eventually.of_forall fun z => by simp [translated,shifted,slid,Row.slide,Row.graph]
  apply hg.congr
  exact Eventually.of_forall fun z => by simp [translated,shifted,slid,Row.slide,Row.graph]

end Comparison
end STLC3
