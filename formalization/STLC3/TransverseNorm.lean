/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FirstScaleRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

variable {F : Frame} {x y z : ℝ → State} {r M D : Value tiny}

def determinant (F : Frame) (x y : ℝ → State) := along tiny (fun s => area F (x s) (y s))

lemma det_reverse (F : Frame) (x y : ℝ → State) :
    determinant F y x = -determinant F x y :=
  along_eq.mpr (Eventually.of_forall fun _ => area_swap _ _ _)

lemma area_row_norm (F : Frame) (h : mag tiny x ≲ₐ r) :
    mag tiny (fun s => area F (x s)) ≲ₐ r := by
  apply mag_difference
  · rw [mag_smul]
    exact (Dominated.abs_left.mpr (fixed_row (coord F 0) h)).mul_bound (mag_const _)
  rw [mag_smul]
  exact (Dominated.abs_left.mpr (fixed_row (coord F 1) h)).mul_bound (mag_const _)

lemma det_nonzero (hr : r ≠ 0) (hd : r ≲ₐ determinant F x y) :
    determinant F x y ≠ 0 := by
  intro he
  rw [he] at hd
  exact hr hd.zero

lemma row_size (hr : r ≠ 0) (hm : M ≠ 0) (hx : mag tiny x ≲ₐ r)
    (hd : r*M ≲ₐ determinant F x y) :
    M*mag tiny (fun s => row F (x s) (y s)) ≲ₐ 1 := by
  have hn := det_nonzero (mul_ne_zero hr hm) hd
  have he : (fun s => area F (x s) (y s) • row F (x s) (y s)) =ᶠ[tiny]
      (fun s => area F (x s)) := by
    have hh : ∀ᶠ s in tiny, area F (x s) (y s) ≠ 0 :=
      Ultrafilter.eventually_not.mpr (fun h => hn (along_eq.mpr h))
    filter_upwards [hh] with s hs
    exact smul_inv_smul₀ hs _
  have hf := area_row_norm F hx
  rw [← mag_eq he,mag_smul] at hf
  have hh := ((Dominated.abs_right.mpr hd).mul_right _).trans hf
  rw [mul_assoc,mul_comm r] at hh
  exact (show M*mag tiny (fun s => row F (x s) (y s))*r ≲ₐ 1*r from by
    rw [one_mul]; exact hh).cancel hr

lemma row_value (hr : r ≠ 0) (hd : r ≲ₐ determinant F x y)
    (hz : determinant F x z ≲ₐ r) :
    along tiny (fun s => row F (x s) (y s) (z s)) ≲ₐ 1 := by
  simp_rw [row_eq,along_div]
  exact Dominated.div (by rw [one_mul]; exact hz.trans hd) (det_nonzero hr hd)

end Transport
end STLC3
