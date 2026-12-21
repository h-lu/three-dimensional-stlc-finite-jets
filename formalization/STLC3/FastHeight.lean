/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

open ArcFlow
variable {a : ℝ → ℝ} {v : Input m} {V : Field} {e : ℕ} {u : State}

open Turn
variable {j : Label m} {C : ℝ}

variable {t : ℝ → ℝ} {H : Stage F X X.opposite α M N n n}

variable {w}
/-- The true forward or backward axis is available as a source. Which
one applies also determines the sign of the leading normal component
of the offset, via the Euler derivative of the signed axis time. -/
lemma Negative.match_sign (hn : w.Negative (X.vertex j))
    (h : f.Realizes H.left H.right b c) (hb : 0 < b) (hα : α ≤ 2*b)
    (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0)
    (hk : 0 < k) (hl : Leading k (offset w.raised X j t) u) :
    (F.Z u ≤ 2*b*‖F.P u‖ ∧ 0 ≤ w.normal 0 u) ∨
    (-F.Z u ≤ 2*b*‖F.P u‖ ∧ w.normal 0 u ≤ 0) := by
  have hs := (both_directions X j H.left.pos H.right.pos ha ht).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have he := (drift_leading w.raised_analytic w.raised_zero ha ht hl hk).clm w.normal_analytic
  rw [map_smul,smul_eq_mul] at he
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨_,_,hd⟩ := hn.raised h (X.velocity_analytic (corner j))
  rcases time_cases ha ht with hpos|hneg
  · left
    constructor
    · apply section_upper hl
      filter_upwards [hs,hpos,w.both h hb] with s h₁ h₂ h₃
      have hh := h₃.1 (Turn.axis X j t s,0) (H.first ⟨h₁.1 h₂.1,rfl⟩)
      rw [Frame.gain,sub_nonpos] at hh
      rw [offset,map_sub,map_sub,norm_sub_rev]
      exact hh
    refine nonneg_of_mul_nonneg_right (at_scale he ?_) hk'
    filter_upwards [hpos,w.drift_normal h (X.vertex j) t,hd] with s h₁ h₂ h₃
    rw [h₂]
    exact mul_nonneg h₁.2 h₃.2.2.le
  right
  constructor
  · apply section_lower hl
    filter_upwards [hs,hneg,w.both h hb] with s h₁ h₂ h₃
    have hh := h₃.2 (Turn.axis X j t s,0) (H.last ⟨h₁.2 h₂.1,rfl⟩)
    rw [Frame.gain,sub_nonpos] at hh
    rw [offset,map_sub,neg_sub,map_sub]
    exact hh.trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))
  apply nonpos_of_mul_nonpos_right _ hk'
  refine neg_nonneg.mp (at_scale he.neg ?_)
  filter_upwards [hneg,w.drift_normal h (X.vertex j) t,hd] with s h₁ h₂ h₃
  rw [h₂]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h₁.2 h₃.2.2.le)

lemma Negative.match_height (hn : w.Negative (X.vertex j))
    (h : f.Realizes H.left H.right b c) (hb : 0 < b) (hα : α ≤ 2*b)
    (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0)
    (hk : 0 < k) (hl : Leading k (offset w.raised X j t) u) :
    |F.Z u| ≤ 2*b*‖F.P u‖ ∧ |w.normal 0 u| ≤ 3*b*‖F.P u‖ := by
  have he := abs_le.mp (w.normal_one h u)
  have hp := mul_nonneg b.coe_nonneg (norm_nonneg (F.P u))
  rcases hn.match_sign h hb hα ha ht hk hl with hs|hs <;>
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

lemma Negative.fast_data (hn : w.Negative (X.vertex j)) (A : RadialArc w.plane)
    (h : f.Realizes H.left H.right b c) (hb : 0 < b) (hα : α ≤ 2*b)
    (hm : F.P (X.vertex j 0) ≠ 0) :
    ∃ t k u, Leading k (drift w.raised (X.vertex j) t) u ∧ F.P u ≠ 0 ∧
      dot (F.P (X.vertex j 0)) (F.P u) = 0 ∧ |w.normal 0 u| ≤ 3*b*‖F.P u‖ := by
  obtain ⟨t,ha,ht,he⟩ := match_exists w.raised_analytic w.raised_zero hm
  obtain ⟨k,u,hk,hu,hl⟩ := hn.offset_order A h ha ht
  obtain ⟨hz,hp⟩ := hn.match_height h hb hα ha ht hk hl
  have hv : F.P u ≠ 0 := by
    intro hv
    rw [hv,norm_zero,mul_zero,abs_nonpos_iff] at hz
    have hh := F.point_coord u
    rw [hv,hz] at hh
    exact hu (hh.symm.trans (map_zero F.symm))
  have ho : along F (F.P (X.vertex j 0)) u = 0 :=
    (hl.clm (A := fun _ => along F (F.P (X.vertex j 0))) analyticAt_const).unique
      ((Leading.zero k).congr (EventuallyEq.symm he))
  refine ⟨t,k,_,drift_leading w.raised_analytic w.raised_zero ha ht hl hk,?_,?_,?_⟩
  · rw [map_smul]
    exact smul_ne_zero (by exact_mod_cast hk.ne') hv
  · rw [← along_eq,map_smul,ho,smul_zero]
  rw [map_smul,smul_eq_mul,abs_mul,map_smul,norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

end Visit
end Hierarchy.Family
end STLC3
