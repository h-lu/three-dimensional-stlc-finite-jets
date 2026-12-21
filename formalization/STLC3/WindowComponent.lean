/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarginExit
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

def leftLength (b t : ℝ) :=
  exitAt (fun x => R.margin t (R.A t - x)) (R.d t / 2) b

def rightLength (b t : ℝ) :=
  exitAt (fun x => R.margin t (R.A t + x)) (R.d t / 2) b

def component (b : ℝ) : Row := { R with
  lo := fun t => R.A t - R.leftLength b t
  hi := fun t => R.A t + R.rightLength b t }

lemma in_component (b t x : ℝ) :
    x ∈ (R.component b).band t ↔ R.A t - x ≤ R.leftLength b t ∧ x - R.A t ≤ R.rightLength b t := by
  simp only [band,component,mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

end Row

structure SectionAt (R : Row) (b t : ℝ) : Prop where
  positive : 0 < R.d t
  interior : R.A t ∈ Ioo (R.lo t) (R.hi t)
  limited : ∀ x ∈ R.band t, |x-R.A t| ≤ b
  safe : ∀ x ∈ R.band t, R.d t / 2 ≤ R.margin t x
  west : R.A t - R.lo t = b ∨ R.margin t (R.lo t) = R.d t / 2
  east : R.hi t - R.A t = b ∨ R.margin t (R.hi t) = R.d t / 2

lemma SectionAt.arc (h : SectionAt R b t) : R.A t ∈ R.band t := Ioo_subset_Icc_self h.interior

lemma Row.sectionAt (R : Row) (hb : 0 < b) (hp : 0 < R.d t)
    (hc : ∀ x : ℝ, |x-R.A t| ≤ b → ContinuousAt (R.margin t) x) :
    SectionAt (R.component b) b t := by
  have hw : ExitAt (fun x => R.margin t (R.A t-x)) (R.d t/2) b (R.leftLength b t) := by
    apply exit_at hb (by rw [sub_zero]; exact half_lt_self hp)
    intro x hx
    have hh : |R.A t - x - R.A t| ≤ b := by simpa [abs_of_nonneg hx.1] using hx.2
    exact ((hc _ hh).comp (f := fun x => R.A t-x)
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have he : ExitAt (fun x => R.margin t (R.A t+x)) (R.d t/2) b (R.rightLength b t) := by
    apply exit_at hb (by rw [add_zero]; exact half_lt_self hp)
    intro x hx
    have hh : |R.A t + x - R.A t| ≤ b := by simpa [abs_of_nonneg hx.1] using hx.2
    exact ((hc _ hh).comp (f := fun x => R.A t+x)
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  refine ⟨hp,⟨sub_lt_self _ hw.positive,lt_add_of_pos_right _ he.positive⟩,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (R.in_component _ _ _).mp hx
    change |x-R.A t| ≤ b
    exact abs_le.mpr ⟨by linarith [hw.bound],h₂.trans he.bound⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (R.in_component _ _ _).mp hx
    change R.d t / 2 ≤ R.margin t x
    rcases le_total x (R.A t) with h|h
    · simpa only [sub_sub_cancel] using hw.safe (R.A t-x) ⟨sub_nonneg.mpr h,h₁⟩
    simpa only [add_sub_cancel] using he.safe (x-R.A t) ⟨sub_nonneg.mpr h,h₂⟩
  · simp only [component,sub_sub_cancel]
    exact hw.terminal
  simp only [component,add_sub_cancel_left]
  exact he.terminal

end Comparison
end STLC3
