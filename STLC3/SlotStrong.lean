/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordScene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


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

theorem strong_pick (hj : f.Live j) (a : f.Pick j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ‖F.P (f.strip j (a.path s))‖ * |f.toll (a.path s).1 j| ≤
        C * |(a.path s).1 * f.sweep j (fun _ => F.P) (a.path s)| := by
  have hc := A.crossing (a.visit.slot_negative A.actual a.slot hj)
  obtain ⟨D,hd,hh⟩ := radial_bounds a.visit.analytic a.visit.zero (.inr a.visit.pos)
  have ht := radial_map (ContinuousLinearMap.fst ℝ ℝ ℝ) a.analytic
  have hb : 0 < (b:ℝ) := A.width
  refine ⟨80*b*D,mul_pos (by positivity) (zero_lt_one.trans_le hd),?_⟩
  filter_upwards [hc,hh,a.visit.slot_price a.slot hj,a.cross_eq,a.positive,a.visit.pos,
    ht.filter_mono nhdsWithin_le_nhds] with s hs hd' hl he hp hg ht'
  change radial a.visit.base s = (radial a.path s).1 at ht'
  have h₁ := hs.2
  rw [hl,abs_neg,he,abs_mul,abs_of_pos hp] at h₁
  refine h₁.le.trans ?_
  rw [abs_mul,abs_of_pos (show 0 < (a.path s).1 from hg),mul_assoc (80*(b:ℝ)) D]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc,← ht']
  exact mul_le_mul_of_nonneg_right hd'.2.2 (abs_nonneg _)

/-- The quantitative transverse bound holds with one constant over the
entire segment. Elapsed time is held fixed when differentiating in s. -/
theorem strong_slot (hj : f.Live j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      ‖F.P (f.strip j (s,r))‖ * |f.toll s j| ≤
        C * |s * f.sweep j (fun _ => F.P) (s,r)| := by
  have hp : AnalyticAt ℝ (fun z => F.P (f.strip j z)) 0 :=
    (F.P.analyticAt _).comp (f.strip_analytic j)
  have hl : AnalyticAt ℝ (fun z : ℝ × ℝ => f.toll z.1 j) 0 :=
    (component f.toll_analytic j).comp_of_eq (analytic_fst _) rfl
  have hr : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1 * f.sweep j (fun _ => F.P) z) 0 :=
    (analytic_fst _).fun_mul (f.sweep_analytic j (J := fun _ => F.P) analyticAt_const)
  exact norm_ratio (f := f) (j := j)
    (p := fun z => F.P (f.strip j z)) (l := fun z => f.toll z.1 j)
    (r := fun z => z.1 * f.sweep j (fun _ => F.P) z) hp hl hr (A.strong_pick hj)

theorem strip_nonzero (j : Fin n) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j), F.P (f.strip j (s,r)) ≠ 0 := by
  have hp : AnalyticAt ℝ (fun z => F.P (f.strip j z)) 0 :=
    (F.P.analyticAt _).comp (f.strip_analytic j)
  apply check_slot (p := fun z => F.P (f.strip j z) ≠ 0)
  · apply (FiniteTest.eq (analytic_sqnorm hp) (analyticAt_const (v := (0:ℝ)))).neg.congr
    exact Eventually.of_forall fun z => by simp
  intro a
  exact a.visit.nonzero A.actual A.pos A.width A.groups

theorem sweep_nonzero (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      f.sweep j (fun _ => F.P) (s,r) ≠ 0 := by
  obtain ⟨C,_,hh⟩ := A.strong_slot hj
  filter_upwards [hh,f.toll_pos,A.strip_nonzero j] with s hs ht hp r hr he
  have hl := hs r hr
  rw [he,mul_zero,abs_zero,mul_zero] at hl
  exact (mul_pos (norm_pos_iff.mpr (hp r hr)) (abs_pos.mpr (ht.1 j).ne')).not_ge hl

end Scene
end Hierarchy.Family
end STLC3
