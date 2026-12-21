/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RawNormalized
public import STLC3.SlotAdmits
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

variable {D M : Value tiny}


def Axial (B : Slot) :=
  ∀ᶠ s in tiny, B.c s ≠ 0 ∧ B.L s (B.F.point 0 1) = B.c s • B.F.point 0 1

lemma Regular.vertical_derivative (h : B.Regular u) (hb : B.Axial) :
    (B.moved u).dpZ ≲ₐ (B.moved u).z := by
  let W : Field := fun _ => B.F.point 0 1
  let t := fun s => (B.c s)⁻¹
  have he (s : ℝ) (hs : B.c s ≠ 0 ∧ B.L s (B.F.point 0 1) = B.c s • B.F.point 0 1) :
      B.sample W t u s = ⟨B.F.point 0 1,0⟩ := by
    have hf : B.field W t s = W := by
      funext y
      simp only [field,Transport.units,W,t,hs.2,inv_smul_smul₀ hs.1]
    simp only [sample,jet,hf,W,fderiv_fun_const,Pi.zero_apply]
  have hd : (B.moved u).change (B.sample W t u) = (B.moved u).dpZ := by
    apply along_eq.mpr
    filter_upwards [hb] with s hs
    rw [he s hs,Point.change]
    simp only [_root_.zero_apply,map_zero,add_zero]
    rfl
  have hv : (B.atArc u).val (B.sample W t u) = (B.moved u).z := by
    apply along_eq.mpr
    filter_upwards [hb] with s hs
    rw [he s hs]
    rfl
  rw [← hd,← hv]
  exact h.freeze t (show AnalyticAt ℝ W 0 from analyticAt_const)

/-- In this case there is no uniform bound on J or dp. -/
structure Unmarked (B : Slot) (u : ℝ → ℝ) (D : Value tiny) : Prop extends B.Regular u where
  core : (B.atArc u).Core
  axis : B.Axial
  positive : 0 < D
  small : D ≲ₐ 1
  ref_e : (B.atArc u).Ee ≲ₐ D
  letter : (B.atArc u).Letter (B.active u)
  column : (B.atArc u).eD (B.active u) ≲ₐ D
  moving : 0 < (B.atArc u).a (B.active u)
  paid : (B.atArc u).val (B.active u) ≲ₐ (B.atArc u).charge D

namespace Unmarked
variable (h : B.Unmarked u D)
include h

lemma offset : (B.atArc u).Offset (B.active u) (B.lag u) :=
  ⟨h.moving,h.letter.second,h.toRegular.step⟩

lemma fee : (B.atArc u).val (B.active u) ≲ₐ (B.atArc u).ξ :=
  h.paid.trans (by rw [Site.charge,mul_comm]; exact h.small.bounded _)

lemma shifted : (B.moved u).Core := h.offset.core h.core h.fee

lemma vertical : (B.moved u).dpZ ≲ₐ (B.moved u).z :=
  h.toRegular.vertical_derivative h.axis

lemma free : (B.moved u).clear.Free D :=
  h.shifted.free h.vertical h.positive h.small h.toRegular.reference h.ref_e

lemma light : (B.moved u).clear.Light (B.active u) D :=
  h.shifted.light h.vertical
    (h.offset.active ⟨h.letter,h.moving,h.fee,h.toRegular.price.trans h.fee⟩).toLetter
    (h.toRegular.freeze B.d h.vel) h.column

end Unmarked
end Slot
end Transport
end STLC3
