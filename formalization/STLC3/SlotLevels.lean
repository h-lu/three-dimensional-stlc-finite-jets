/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

/-- Projection bounds for bracket order k+1. -/
structure Level (B : Slot) (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) (k : ℕ) : Prop where
  first : (B.atArc u).σ^k * (B.moved u).a (B.probe W t (k+1) u) ≲ₐ 1
  second : (B.atArc u).σ^k * (B.moved u).b (B.probe W t (k+1) u) ≲ₐ 1/(B.atArc u).σ
  derivative : mag tiny (fun s => (B.probe W t (k+1) u s).D) ≲ₐ 1

lemma probe_step (B : Slot) (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) (k : ℕ) :
    (B.atArc u).F (B.probe W t k u) = (B.atArc u).val (B.probe W t (k+1) u) := by
  apply along_eq.mpr
  refine Eventually.of_forall fun s => ?_
  unfold probe
  rw [ad_succ]
  rfl

lemma probe_one (B : Slot) (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) :
    (B.atArc u).F (B.sample W t u) = (B.atArc u).val (B.probe W t 1 u) :=
  B.probe_step u W t 0

namespace Bounds
variable (h : B.Bounds u)
include h

lemma commutator :
    (B.atArc u).next (B.active u) (B.bend u) (B.curve u) =ᶠ[tiny]
      B.probe B.V B.d 1 u := by
  filter_upwards [h.basis,h.toRegular.scaled] with s hb hs
  rw [probe,show 1 = 0+1 from rfl,ad_succ,ad_zero]
  exact (jet_bracket hb.field hs.field).symm

lemma flow :
    (B.atArc u).dotS (B.active u) (B.bend u) (B.curve u) (B.rate u) ≲ₐ
      |(B.atArc u).S (B.active u)| + (|(B.atArc u).σ*
        (B.atArc u).val (B.probe B.V B.d 2 u)| +
        (B.atArc u).ξ/(B.atArc u).a (B.active u) + |(B.atArc u).P|)/(B.atArc u).σ := by
  have he : (B.atArc u).F ((B.atArc u).next (B.active u) (B.bend u) (B.curve u)) =
      (B.atArc u).val (B.probe B.V B.d 2 u) := by
    rw [← B.probe_step u B.V B.d 1]
    exact along_eq.mpr (h.commutator.mono fun s hs => congrArg ((B.point (path u s)).F) hs)
  rw [← he]
  apply h.offset.flow h.marked h.toRegular.motion h.hess
  have hd : mag tiny (fun i =>
      ((B.atArc u).next (B.active u) (B.bend u) (B.curve u) i).D) =
        mag tiny (fun s => (B.probe B.V B.d 1 u s).D) :=
    along_eq.mpr (h.commutator.mono fun s hs => congrArg (fun j : Jet => ‖j.D‖) hs)
  rw [hd]
  exact h.first

lemma level (hw : AnalyticAt ℝ W 0) (l : B.Level u W t k) :
    (B.moved u).Level (B.probe W t (k+1) u) ((B.atArc u).σ^k) :=
  ⟨below (pow_nonneg h.core.lower.le _) (pow_le_one₀ h.core.lower.le h.core.upper),
    l.first,l.second,h.toRegular.freeze_ad t (k+1) hw⟩

lemma shift (hw : AnalyticAt ℝ W 0) (l : B.Level u W t k) :
    (B.atArc u).σ^k*(B.atArc u).pair (B.active u) (B.probe W t (k+1) u) -
      (B.moved u).a (B.active u)/(B.atArc u).σ*((B.atArc u).σ^(k+1)*
        (B.atArc u).val (B.probe W t (k+2) u)) ≲ₐ
      |(B.atArc u).σ^k*(B.atArc u).val (B.probe W t (k+1) u)| +
      (B.atArc u).a (B.active u)/(B.atArc u).σ*
        ((B.atArc u).σ*|(B.atArc u).S (B.active u)|+|(B.atArc u).P|) +
        (B.atArc u).ξ/(B.atArc u).σ := by
  rw [pow_succ',← B.probe_step u W t (k+1)]
  exact h.offset.shift h.marked (h.level hw l)
    (mag_row h.core.dual (mag_eval l.derivative h.core.vertical))

end Bounds
end Slot
end Transport
end STLC3
