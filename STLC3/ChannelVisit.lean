/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelPlane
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

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius

variable (L : Channel F X l) {C : ℝ}

namespace Visit

lemma proj_control (w : f.Visit) (C : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      |jac (Turn.restrict F (w.normal s) (L.proj (w.raised s))) - Turn.area F (L.proj 0)| ≤
        |Turn.area F (L.proj 0)| / 4 ∧
      overhead F (w.normal s) (L.proj (w.raised s)) * C ≤ |Turn.area F (L.proj 0)| / 4 := by
  have h := (w.normal_analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).prodMk_nhds (L.proj_limit.tendsto.comp w.raised_limit)
  have hh := (((jac_cont.comp (restrict_cont F)).continuousAt.tendsto.comp h).sub_const
    (Turn.area F (L.proj 0))).abs
  have ho := ((overhead_cont F).continuousAt.tendsto.comp h).mul_const C
  have hp : 0 < |Turn.area F (L.proj 0)| / 4 := div_pos (abs_pos.mpr L.proj_ne) (by norm_num)
  simp only [Function.comp_apply,restrict_eq L.proj_up,Turn.area,sub_self,abs_zero] at hh
  have hz : overhead F (w.normal 0) (L.proj 0) = 0 := by simp [overhead,L.proj_up]
  rw [hz,zero_mul] at ho
  exact (hh.eventually_le_const hp).and (ho.eventually_le_const hp)

lemma Negative.channel (hn : w.Negative V) (A : RadialArc w.plane)
    (h : f.Realizes P Q b c) (hv : AnalyticAt ℝ V 0)
    (hc : 0 < C) (ht : w.Transverse V C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Orients (Turn.area F (L.proj 0)) (w.liftCross V s)
      (L.jacobian w.raised V s) := by
  have ha := hn.actual A h hv hc ht
  filter_upwards [ha.nonzero,hn.lift_cost h hv ht,w.normal_unit,w.projected,
    (L.proj_jacobian w.raised_analytic w.raised_zero).filter_mono nhdsWithin_le_nhds,
    w.proj_control L C] with s hs hm hu hp he hj
  rw [← he,liftCross,hp.2]
  refine project_bound hu L.proj_ne ?_ ?_ hj.1
  · rw [← hp.2]; exact hs.2
  rw [← hp.2]
  refine (mul_le_mul_of_nonneg_left hm.le (overhead_nonneg _ _ _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj.2 (abs_nonneg _)

lemma WeakConflict.channel (h : w.WeakConflict (X.vertex l) V)
    (A : RadialArc w.plane) (hr : f.Realizes P Q b c)
    (hv : AnalyticAt ℝ V 0) (hc : 0 < C)
    (ht : w.Transverse (X.vertex l) C) (hu : w.Transverse V C)
    (ha : Dial (L.Y.A ∘ w.raised)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < L.jacobian w.raised V s := by
  have hl := h.left.channel L A hr (X.velocity_analytic (corner l)) hc ht
  have hh := h.right.channel L A hr hv hc hu
  filter_upwards [hl,hh,h.opposite,L.jacobian_neg w.raised_analytic w.raised_zero ha]
    with s h₁ h₂ h₃ h₄
  have he := mul_pos h₁.1 h₂.1
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Turn.area F _) (w.liftCross _ s)] at he
  have hx := neg_of_mul_pos_right he
    (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h₃)
  exact pos_of_mul_neg_right hx h₄.le

end Visit
end Hierarchy.Family
end STLC3
