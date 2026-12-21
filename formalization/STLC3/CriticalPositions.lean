/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CriticalRow
public import STLC3.HeightRectangle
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
variable {l u h a b c w x y z t s k M L : ℝ} {f g : ℝ → ℝ}

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F G : E × ℝ → ℝ} {R : E → ℝ}

def slice (F : E × ℝ → ℝ) (p : E) (x : ℝ) := F (p,x)

def ratio (F G : E × ℝ → ℝ) (R : E → ℝ) (z : E × ℝ) :=
  (G z + R z.1) / F z

lemma ratio_tame (hf : Func F) (hg : Func G) (hr : Func R) :
    Func (ratio F G R) := (hg.add (hr.comp Func.fst)).div hf

def rowDeriv (F : E × ℝ → ℝ) (z : E × ℝ) := deriv (slice F z.1) z.2

lemma row_deriv_tame (hf : Func F) : Func (rowDeriv F) :=
  hf.deriv Func.fst Func.snd

lemma row_frontiers (hf : Func F) :
    ∃ s : Finset (E → ℝ), (∀ χ ∈ s, Func χ) ∧
      ∀ p y, Position.Boundary (slice F p) y → ∃ χ ∈ s, y = χ p := by
  classical
  obtain ⟨a,ha,ha'⟩ := ((Func.const 0).le (row_deriv_tame hf)).fronts
  obtain ⟨b,hb,hb'⟩ := ((row_deriv_tame hf).le (Func.const 0)).fronts
  refine ⟨a ∪ b,fun χ h => (Finset.mem_union.mp h).elim (ha χ) (hb χ),?_⟩
  intro p y hy
  rcases hy with hy|hy
  · obtain ⟨χ,hχ,he⟩ := ha' p y hy
    exact ⟨χ,Finset.mem_union_left _ hχ,he⟩
  obtain ⟨χ,hχ,he⟩ := hb' p y hy
  exact ⟨χ,Finset.mem_union_right _ hχ,he⟩

def CriticalAt (F G : E × ℝ → ℝ) (R : E → ℝ) (p : E) (h l u y : ℝ) :=
  y ∈ Ioo l u ∧ R p < h*F (p,y) - G (p,y) ∧ F (p,y) ≠ 0 ∧
    rowDeriv (ratio F G R) (p,y) = 0

/-- All slopes and all search intervals use the same finite set of
functions of the parameter alone. -/
theorem critical_positions (hf : Func F) (hg : Func G) (hr : Func R) :
    ∃ s : Finset (E → ℝ), (∀ χ ∈ s, Func χ) ∧
      ∀ p h l u, Bracket (slice F p) (slice G p) (R p) h l u →
        ∃ χ ∈ s, CriticalAt F G R p h l u (χ p) := by
  obtain ⟨s,hs,hb⟩ := row_frontiers (ratio_tame hf hg hr)
  refine ⟨s,hs,?_⟩
  intro p h l u B
  obtain ⟨y,hy,hh,he,hd⟩ := B.critical
  obtain ⟨χ,hχ,hχ'⟩ := hb p y he
  exact ⟨χ,hχ,hχ' ▸ (show CriticalAt F G R p h l u y from
    ⟨hy,hh,B.nonzero y (Ioo_subset_Icc_self hy),hd⟩)⟩

lemma critical_tame (hf : Func F) (hg : Func G) (hr : Func R)
    {p : P → E} {s l u a : P → ℝ} (hp : Func p) (hs : Func s)
    (hl : Func l) (hu : Func u) (ha : Func a) :
    Rel (fun x => CriticalAt F G R (p x) (s x) (l x) (u x) (a x)) := by
  have hw := hp.prod ha
  have hd := hf.comp hw
  exact ((hl.lt ha).and (ha.lt hu)).and
    (((hr.comp hp).lt ((hs.mul hd).sub (hg.comp hw))).and
      ((hd.eq (Func.const 0)).neg.and
        (((row_deriv_tame (ratio_tame hf hg hr)).comp hw).eq (Func.const 0))))

end Comparison
end STLC3
