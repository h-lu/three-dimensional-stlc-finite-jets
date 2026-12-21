/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotStrong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
lemma Orients.cancel {a x y d : ℝ} (h : Orients a (d*x) (d*y)) (hd : 0 < d) :
    Orients a x y := by
  have hp : 0 < d^2 * (a*x*y) := by convert h.1 using 1; ring
  have he := h.2
  rw [abs_mul,abs_mul d,abs_of_pos hd,mul_left_comm,mul_left_comm 2] at he
  exact ⟨pos_of_mul_pos_right hp (sq_nonneg _),le_of_mul_le_mul_left he hd⟩

lemma orients_test {g r : ℝ × ℝ → ℝ} (a : ℝ) (hg : AnalyticAt ℝ g 0)
    (hr : AnalyticAt ℝ r 0) : FiniteTest (fun z => Orients a (g z) (r z)) := by
  have h₁ := FiniteTest.lt (analyticAt_const (v := (0:ℝ)))
    (((analyticAt_const (v := a)).fun_mul hg).fun_mul hr)
  have h₂ := FiniteTest.le ((analyticAt_const (v := a^2)).fun_mul (hg.fun_pow 2))
    ((analyticAt_const (v := (2:ℝ)^2)).fun_mul (hr.fun_pow 2))
  apply (h₁.and h₂).congr
  filter_upwards with z
  unfold Orients
  rw [← sq_le_sq₀ (by positivity : 0 ≤ |a| * |g z|) (by positivity : 0 ≤ 2 * |r z|),
    mul_pow,mul_pow,sq_abs,sq_abs,sq_abs]
end Turn

namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)
include A


theorem project_slot (hj : f.Live j) (hπ : AnalyticAt ℝ π 0)
    (hz : fderiv ℝ π 0 (F.point 0 1) = 0) (hπ' : Turn.area F (fderiv ℝ π 0) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      Orients (Turn.area F (fderiv ℝ π 0)) (f.sweep j (fun _ => F.P) (s,r))
        (f.sweep j (fderiv ℝ π) (s,r)) := by
  apply check_slot (f := f) (j := j) (orients_test _
    (f.sweep_analytic j (J := fun _ => F.P) analyticAt_const)
    (f.sweep_analytic j hπ.fderiv))
  intro a
  obtain ⟨p⟩ := A.arc a.visit
  have hn := a.visit.slot_negative A.actual a.slot hj
  have ha : α ≤ 2*b := by linarith [A.penalty,show 0 < (b:ℝ) from A.width]
  have h := hn.project_true p A.actual A.width ha (X.velocity_analytic (corner (i j)))
    (A.crossing hn) hπ hz hπ'
  filter_upwards [h,a.cross_eq,a.project_eq hπ,a.positive] with s hs he hu hp
  rw [he,hu] at hs
  exact hs.cancel hp

theorem strong_projection (hj : f.Live j) (hπ : AnalyticAt ℝ π 0)
    (hz : fderiv ℝ π 0 (F.point 0 1) = 0) (hπ' : Turn.area F (fderiv ℝ π 0) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      ‖F.P (f.strip j (s,r))‖ * |f.toll s j| ≤
        C * |s * f.sweep j (fderiv ℝ π) (s,r)| := by
  obtain ⟨C,hC,hh⟩ := A.strong_slot hj
  refine ⟨C*2/|Turn.area F (fderiv ℝ π 0)|,by positivity,?_⟩
  filter_upwards [hh,A.project_slot hj hπ hz hπ'] with s hs ht r hr
  refine (hs r hr).trans ?_
  rw [abs_mul,abs_mul,div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr hπ')]
  linarith only [mul_le_mul_of_nonneg_left (ht r hr).2 (mul_nonneg hC.le (abs_nonneg s))]

end Scene
end Hierarchy.Family
end STLC3
