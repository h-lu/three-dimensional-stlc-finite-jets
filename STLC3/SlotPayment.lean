/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotLight
public import STLC3.SlotUniform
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

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

variable {D : ℝ → ℝ}


def pay (B : Slot) (W : Field) (t : ℝ → ℝ) (z : Domain) :=
  (B.body z.1).payment (B.field W t z.1) z

def balance (B : Slot) (D : ℝ → ℝ) (z : Domain) := |B.P z| + B.ξ z.1*D z.1

def allowance (B : Slot) (W : Field) (t D : ℝ → ℝ) (z : Domain) :=
  |B.pay W t z| + |B.Z W t 0 z| + |B.Z B.V B.d 0 z| + B.balance D z

def shifts (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ) (D : ℝ → ℝ) (n : ℕ) :
    Band Domain (κ × Fin n) where
  lo z := B.speed z/2/B.σ z.1
  hi z := 2*B.speed z/B.σ z.1
  rate j := B.slope (B.Z (Y j.1) (d j.1) j.2.val)
  slope j := B.Z (Y j.1) (d j.1) (j.2.val+1)
  error j z := |B.Z (Y j.1) (d j.1) j.2.val z| + |B.Z B.V B.d 0 z| +
    B.balance D z / B.σ z.1

lemma At.pay (h : B.At z) (hw : AnalyticAt ℝ (B.field W t z.1) ((B.body z.1).q z)) :
    HasDerivAt (fun v => B.pay W t (z.1,v)) (B.span z.1 *
      (B.point z).pair (B.played z) (B.reading W t z)) z.2 :=
  to_fraction (q := (B.body z.1).payment (B.field W t z.1))
    h.solves.duration (h.solves.pairing hw)

lemma Regular.pay_slope (h : B.Regular u) (t : ℝ → ℝ) (hw : AnalyticAt ℝ W 0) :
    along tiny (fun s => B.slope (B.pay W t) (path u s)) =
      (B.atArc u).pair (B.active u) (B.sample W t u) := by
  apply along_eq.mpr
  filter_upwards [h.atPoint,h.field_scaled t hw] with s hs he
  exact B.slope_eq hs.nonzero (hs.pay he)

lemma balance_along (B : Slot) (u D : ℝ → ℝ) :
    along tiny (fun s => B.balance D (path u s)) = (B.atArc u).gap (along tiny D) := by
  unfold balance
  rw [along_add,along_abs,along_mul]
  rfl

namespace Data
variable (h : B.Data)
include h

lemma pay (ht : one.known t) (hw : AnalyticAt ℝ W 0) : OnStrip (B.pay W t) :=
  h.p.clm (h.value ht hw)

lemma balance (hD : one.known D) : OnStrip (B.balance D) :=
  h.P.abs.add ((OnStrip.parameter h.ξ).mul (OnStrip.parameter hD))

lemma allowance (ht : one.known t) (hw : AnalyticAt ℝ W 0) (hD : one.known D) :
    OnStrip (B.allowance W t D) :=
  ((((h.pay ht hw).abs).add (h.Z ht hw 0).abs).add (h.Z h.d h.vel 0).abs).add (h.balance hD)

lemma shifts (hd : ∀ i, one.known (d i)) (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hD : one.known D) (n : ℕ) : (B.shifts Y d D n).TameStrip := by
  have hf := OnStrip.parameter h.σ
  exact ⟨(h.speed.div (OnStrip.const 2)).div hf,
    ((OnStrip.const 2).mul h.speed).div hf,fun _ => h.derivative (h.Z (hd _) (hy _) _),
    fun _ => h.Z (hd _) (hy _) _,fun _ =>
      (((h.Z (hd _) (hy _) _).abs).add (h.Z h.d h.vel 0).abs).add ((h.balance hD).div hf)⟩

end Data

end Slot
end Transport
end STLC3
