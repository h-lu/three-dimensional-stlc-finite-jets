/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Rectangle
variable {X Y U V : UnitTime → ℝ} {s t : UnitTime} {x y u v a b : ℝ}



def radius (x y : ℝ) := |x| + |y|

def mag (x y : ℝ) := 1 + y / radius x y

lemma mag_range (h : 0 < radius x y) : mag x y ∈ Icc (0:ℝ) 2 := by
  have hh : |y / radius x y| ≤ 1 := by
    rw [abs_div,abs_of_pos h,div_le_one h]
    exact le_add_of_nonneg_left (abs_nonneg _)
  unfold mag
  exact ⟨by linarith only [(abs_le.mp hh).1],by linarith only [(abs_le.mp hh).2]⟩

lemma mag_bottom (hy : y < 0) : mag 0 y = 0 := by
  rw [mag,radius,abs_zero,zero_add,abs_of_neg hy,div_neg,div_self hy.ne]
  simp

lemma mag_top (hy : 0 < y) : mag 0 y = 2 := by
  rw [mag,radius,abs_zero,zero_add,abs_of_pos hy,div_self hy.ne']
  norm_num

lemma mag_eq_zero (h : 0 < radius x y) (he : mag x y = 0) :
    x = 0 ∧ y < 0 := by
  have hh : y / radius x y = -1 := by unfold mag at he; linarith only [he]
  rw [div_eq_iff h.ne',neg_one_mul] at hh
  have hn : y < 0 := by linarith only [h,hh]
  rw [radius,abs_of_neg hn] at hh
  exact ⟨abs_eq_zero.mp (by linarith only [hh]),hn⟩

lemma mag_eq_two (h : 0 < radius x y) (he : mag x y = 2) :
    x = 0 ∧ 0 < y := by
  have hh : y / radius x y = 1 := by unfold mag at he; linarith only [he]
  rw [div_eq_iff h.ne',one_mul] at hh
  have hn : 0 < y := by linarith only [h,hh]
  rw [radius,abs_of_pos hn] at hh
  exact ⟨abs_eq_zero.mp (by linarith only [hh]),hn⟩

structure Slit (X Y : UnitTime → ℝ) : Prop where
  x : Continuous X
  y : Continuous Y
  away : ∀ s, 0 < radius (X s) (Y s)
  start : X 0 = 0 ∧ 0 < Y 0
  finish : X 1 = 0 ∧ 0 < Y 1
  first : ∀ᶠ s in 𝓝 (0:UnitTime), s ≠ 0 → 0 < X s
  last : ∀ᶠ s in 𝓝 (1:UnitTime), s ≠ 1 → X s < 0
  inside : ∀ s, X s = 0 → 0 < Y s → s = 0 ∨ s = 1

/-- An angular coordinate on the slit plane. Opposite ray has
coordinate zero, the two copies of the positive ray −2 and 2. -/
def angle (X Y : UnitTime → ℝ) (s : UnitTime) :=
  if s = 0 ∨ 0 < X s then -mag (X s) (Y s) else mag (X s) (Y s)

namespace Slit
variable (h : Slit X Y)
include h

lemma start_angle : angle X Y 0 = -2 := by
  simp [angle,h.start.1,mag_top h.start.2]

lemma finish_angle : angle X Y 1 = 2 := by
  simp [angle,h.finish.1,mag_top h.finish.2]

lemma abs_angle (s : UnitTime) : |angle X Y s| = mag (X s) (Y s) := by
  unfold angle
  split <;> simp [abs_of_nonneg (mag_range (h.away s)).1]

lemma bound (s : UnitTime) : angle X Y s ∈ Icc (-2:ℝ) 2 :=
  abs_le.mp ((h.abs_angle s).le.trans (mag_range (h.away s)).2)

lemma negative_axis (he : angle X Y s = 0) : X s = 0 ∧ Y s < 0 :=
  mag_eq_zero (h.away s) (by rw [← h.abs_angle,he,abs_zero])

lemma end_only (he : |angle X Y s| = 2) : s = 0 ∨ s = 1 := by
  rw [h.abs_angle] at he
  exact (mag_eq_two (h.away s) he).elim (h.inside s)

lemma compatible (s : UnitTime) : angle X Y s * X s ≤ 0 := by
  unfold angle
  split
  · next hh =>
      rcases hh with rfl|hh
      · rw [h.start.1,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mag_range (h.away _)).1) hh.le
  next hh =>
    exact mul_nonpos_of_nonneg_of_nonpos (mag_range (h.away _)).1
      (le_of_not_gt (fun hv => hh (.inr hv)))

lemma radius_cont : Continuous fun s => radius (X s) (Y s) := h.x.abs.add h.y.abs

lemma mag_cont : Continuous fun s => mag (X s) (Y s) :=
  continuous_const.add (h.y.div h.radius_cont fun s => (h.away s).ne')

lemma angle_cont : Continuous (angle X Y) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases h₀ : s = 0
  · subst s
    apply h.mag_cont.neg.continuousAt.congr_of_eventuallyEq
    filter_upwards [h.first] with t he
    exact (ite_eq_left (or_iff_not_imp_left.mpr he))
  by_cases h₁ : s = 1
  · subst s
    apply h.mag_cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [h.last, eventually_ne_nhds h₀] with t he ht
    have ht' : X t ≤ 0 := by
      by_cases ht' : t = 1
      · rw [ht',h.finish.1]
      exact (he ht').le
    exact (ite_eq_right (not_or.mpr ⟨ht,not_lt.mpr ht'⟩))
  rcases lt_trichotomy (X s) 0 with hx | hx | hx
  · apply h.mag_cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h₀,h.x.continuousAt.eventually_lt_const hx] with t ht h'
    exact (ite_eq_right (not_or.mpr ⟨ht,h'.not_gt⟩))
  · have hy : Y s < 0 := by
      have hne := h.away s
      rw [hx,radius,abs_zero,zero_add,abs_pos] at hne
      exact lt_of_le_of_ne (le_of_not_gt fun h' => (h.inside s hx h').elim h₀ h₁) hne
    have hq : angle X Y s = 0 := abs_eq_zero.mp (by rw [h.abs_angle,hx,mag_bottom hy])
    rw [ContinuousAt,hq]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs,h.abs_angle,hx,mag_bottom hy] using h.mag_cont.tendsto s
  apply h.mag_cont.neg.continuousAt.congr_of_eventuallyEq
  filter_upwards [h.x.continuousAt.eventually_const_lt hx] with t ht
  exact (ite_eq_left (Or.inr ht))

end Slit
end Rectangle

end STLC3
