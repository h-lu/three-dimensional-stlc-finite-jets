/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PilotCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.PackFlow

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
    {p q y : Pair} {r₀ : ℝ → Pair}


namespace Row
variable (R : Row)

/-- Convert between a horizontal difference and an absolute position. -/
def place (p : Pair) : Pair := (p.1, R.A p.1 + p.2)

def relative (p : Pair) : Pair := (p.1, p.2 - R.A p.1)

def atOffset (p : Pair) : Pair := R.space (R.place p)

def speed (p : Pair) := R.f p.1 (R.atOffset p)
def driveAt (p : Pair) := R.drive p.1 (R.place p).2
def marginAt (p : Pair) := R.margin p.1 (R.place p).2
def vector (p : Pair) : Pair := (R.speed p,-R.driveAt p)

@[simp] lemma place_relative (p : Pair) : R.place (R.relative p) = p := by
  simp [place,relative]

@[simp] lemma place_zero (t : ℝ) : R.place (t,0) = R.onArc t := by
  simp [place,onArc]

lemma place_zone (h : ‖p‖ < δ) : R.place p ∈ R.zone δ := by
  simpa [place,zone,Prod.norm_def,Real.norm_eq_abs] using h

lemma relative_zone (h : p ∈ R.zone δ) : ‖R.relative p‖ < δ := by
  simpa [relative,zone,Prod.norm_def,Real.norm_eq_abs] using h

end Row

namespace Region
variable (h : Region V D)
include h

lemma offset : Near V D (fun z : β × Pair => z.2.1) (fun z => (D z.1).atOffset z.2) := by
  have ht := pack_fst V ℝ ℝ
  have hs := pack_input ht (Eventually.of_forall fun _ => rfl)
  have hh := pack_comp h.height ht hs
  have ha := pack_comp h.position ht hs
  apply Near.of_center h ht (hh.prod (ha.add (pack_snd V ℝ ℝ))) (Eventually.of_forall fun _ => rfl)
  simp [Row.graph]

lemma dynamics : Pack V (fun z : β × Pair => (D z.1).vector z.2) ∧
    Pack V (fun z : β × Pair => (D z.1).marginAt z.2) := by
  have hf := h.offset.value h h.clock
  have ha := h.offset.value h h.horizontal
  have hg := h.offset.value h h.vertical
  have dh := pack_comp (pack_dot h.height) h.offset.time h.offset.small
  have da := pack_comp (pack_dot h.position) h.offset.time h.offset.small
  exact ⟨hf.prod (((da.mul hf).sub ha).linear (-ContinuousLinearMap.id ℝ ℝ)),(dh.mul hf).sub hg⟩

end Region

structure Cruise (R : Row) (p : Pair) (ρ δ : ℝ) (r : ℝ → Pair) : Prop where
  start : r 0 = p
  small : ∀ t : ℝ, |t| < ρ → ‖r t‖ < δ
  velocity : ∀ t : ℝ, |t| < ρ → HasDerivAt r (R.vector (r t)) t
  height : ∀ t : ℝ, |t| < ρ → DifferentiableAt ℝ R.H (r t).1
  position : ∀ t : ℝ, |t| < ρ → DifferentiableAt ℝ R.A (r t).1
  regular : ∀ t : ℝ, |t| < ρ → ContinuousAt R.marginAt (r t)

end Comparison
end STLC3
