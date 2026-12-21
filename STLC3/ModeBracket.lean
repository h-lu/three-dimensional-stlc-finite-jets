/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y r : ℝ} {q p : Space} {t : ℕ}

namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}
namespace Laws
variable (h : D.Laws t Y)
include h

lemma test (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d W)
    (he : D.pay W r = 0) :
    A.constraint ν (D.u ν r) (D.v ν m r) (D.h ν m r) = 0 := by
  have hx := h.x r hr
  rw [pay,(ha _ (h.height _ hr) hx).2,A.pay hx (h.unit r hr)] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos hx _).ne'

lemma diff_payment (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    {e : ℝ} (hb : B.Represents t ν m e W) (hp : D.pay Y r = 0) :
    (D.q r).1^(m-e) * A.diff B ν (D.u ν r) (D.v ν m r) =
      A.b ν (D.u ν r) * D.pay W r := by
  rw [A.diff_eq B ν _ _ (D.h ν m r),h.constraint hr ha hp,mul_zero,sub_zero,
    pay,(hb _ (h.height _ hr) (h.x _ hr)).2,B.pay (h.x _ hr) (h.unit _ hr)]
  exact mul_left_comm ..

lemma force_bracket (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    {e : ℝ} (hb : B.Represents t ν m e W) (hp : ∀ s ∈ Icc (0:ℝ) 1, D.pay Y s = 0)
    (he : D.pay W r = 0) :
    (D.q r).1^(m-e) * ((A.force B ν m).eval (D.u ν r) * D.rotation ν d A r) =
      A.b ν (D.u ν r) * (D.τ * dot3 (D.p r) (comm t Y W (D.q r))) := by
  have hx := h.x _ hr
  have hu := h.angle_rate hr ha
  have hv := h.value_rate hr ha (hp _ hr)
  have hi := h.constraint hr ha (hp _ hr)
  have hj := h.test hr hb he
  have hd := ((h.qx hr).rpow_const (p := m-e) (.inl hx.ne')).mul (A.meet_rate B hu hv hi hj)
  have hg := (A.b_rate hu ν).mul (h.payment_rate hr (hb _ (h.height _ hr) hx).1)
  have hs := uniqueDiffOn_Icc zero_lt_one r hr
  have hh := hd.hasDerivWithinAt.congr (fun s h' => (h.diff_payment h' ha hb (hp _ h')).symm)
    (h.diff_payment hr ha hb (hp _ hr)).symm
  have hl := (hh.derivWithin hs).symm.trans (hg.hasDerivWithinAt.derivWithin hs)
  rw [A.diff_eq B _ _ _ (D.h ν m r),hi,hj,he] at hl
  simpa only [mul_zero,sub_zero,zero_add] using hl

lemma bracket_order (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    {e : ℝ} (hb : B.Represents t ν m e W) (hp : ∀ s ∈ Icc (0:ℝ) 1, D.pay Y s = 0)
    (he : D.pay W r = 0) (hw : 0 < wind ν (D.q r) (Y (D.q r))) (ht : 0 < D.τ)
    (hc : dot3 (D.p r) (comm t Y W (D.q r)) ≤ 0) :
    (A.force B ν m).eval (D.u ν r) ≤ 0 := by
  have hb' := h.active hr ha hw
  have hh := mul_nonpos_of_nonneg_of_nonpos hb'.le (mul_nonpos_of_nonneg_of_nonpos ht.le hc)
  rw [← h.force_bracket hr ha hb hp he] at hh
  exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_right hh
    (Real.rpow_pos_of_pos (h.x _ hr) _)) (h.advances hr ha hw ht)

end Laws
end Piece
end FastSector

end STLC3
