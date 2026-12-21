/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {A : κ → ℝ} {D : ℝ → ℝ}

def nextJet (B : Portion κ n) (i : Fin n) (r : κ) :=
  (B.slot i).sample (B.Y r) (B.d r) (fun _ => 1)

lemma last_signal (B : Portion κ n) (i : Fin n) (r : κ) :
    B.firstAt r (leave i) = (B.site i 1).F (B.nextJet i r) := by
  have he : B.firstAt r (leave i) = along tiny (fun s => B.signal r 0 i (s,1)) :=
    Place.read _ rfl rfl
  exact he.trans ((B.slot i).Z_zero (fun _ => 1) _ _)

lemma last_payment (B : Portion κ n) (i : Fin n) :
    B.priceAt B.E (leave i) = (B.site i 1).P :=
  Place.read (B.payment B.E) rfl rfl

namespace Limits
variable (h : B.Limits m A D)
include h

lemma joined (he : i.val+1 = j.val) :
    ∀ᶠ s in tiny, B.nextJet i (B.l j) s = B.active j 0 s ∧
      (B.site i 1).B s = (B.site j 0).B s := by
  filter_upwards [h.connected] with s hs
  exact ⟨congrArg (jet (Transport.units (B.L s) (B.d (B.l j) s) (B.Y (B.l j)))) (hs i j he).1,
    (hs i j he).2⟩

lemma switch (he : i.val+1 = j.val) :
    B.bracket i j - (B.speed i 1*B.firstAt (B.l j) (leave i) -
      B.speed j 0*B.firstAt (B.l i) (leave i)) ≲ₐ
      |B.priceAt B.E (leave i)| + B.fare D := by
  have hg := h.joined he
  have hp : (B.site i 1).val (B.nextJet i (B.l j)) = (B.site j 0).val (B.active j 0) :=
    along_eq.mpr (hg.mono fun _ e => congrArg₂ Point.val e.2 e.1)
  have hv : (B.site i 1).a (B.nextJet i (B.l j)) = B.speed j 0 :=
    along_eq.mpr (hg.mono fun _ e => congrArg₂ Point.a e.2 e.1)
  have hb : (B.site i 1).pair (B.active i 1) (B.nextJet i (B.l j)) = B.bracket i j :=
    along_eq.mpr (hg.mono fun s e => congrArg (((B.site i 1).B s).pair (B.active i 1 s)) e.1)
  have ht : (B.site i 1).val (B.nextJet i (B.l j)) ≲ₐ B.fare D := by
    rw [hp]
    exact (h.status j (left_mem_Icc.mpr zero_le_one)).paid
  obtain ⟨hw,hd⟩ := (h.segments i).letters (fun _ => 1) (one.const _)
    (Eventually.of_forall fun _ => right_mem_Icc.mpr zero_le_one) (B.l j)
  rw [last_payment,last_signal,last_signal,← hv,← hb]
  exact (h.status i (right_mem_Icc.mpr zero_le_one)).switch ((h.segments i).analytic _) hw hd ht

end Limits
end Portion
end Transport
end STLC3
