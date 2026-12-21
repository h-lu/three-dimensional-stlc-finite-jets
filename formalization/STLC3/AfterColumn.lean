/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitChoose
public import STLC3.TerminalBracket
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
    (f : Family B D F i X univ K) (j : Fin n)

namespace Visit
variable {f} (w : f.Visit)
lemma transport_vector :
    ∀ᶠ s in 𝓝[>] (0:ℝ), fderiv ℝ (flow i X) (w.post s,w.q s) (0,radial w.q s) =
      fderiv ℝ f.surface (f.center (w.base s)) (radial w.base s,radial w.pre s) := by
  have ht := (w.post_analytic.prod w.q_analytic).continuousAt.tendsto
  rw [w.post_zero,w.q_zero] at ht
  filter_upwards [w.freeze_suffix,w.right.eventually f.moving_regular,
    (ht.eventually (flow_analytic i X).eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    w.q_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    w.regular.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    w.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s he hr ha hq hu hb
  have hl := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s (w.post s)).prodMk hq.differentiableAt.hasDerivAt)
  have hh : AnalyticAt ℝ f.surface (w.base s,w.pre s + w.post s) := by
    rw [w.full]; exact hr.analytic
  have hd := hh.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hb.differentiableAt.hasDerivAt.prodMk (hu.differentiableAt.hasDerivAt.add_const (w.post s)))
  have hf := hl.unique (hd.congr_of_eventuallyEq he)
  rw [w.full] at hf
  have hv : ((0:Times n),radial w.q s) = s • ((0:Times n),deriv w.q s) := by simp [radial]
  rw [hv,map_smul,hf,← map_smul]
  rfl

variable (f)

lemma after_pre (s : ℝ) (k : Fin n) :
    (after f j).pre s k = if k ≤ j then f.dur s k else 0 := by
  change spent j (f.dur s) (f.dur s j) k = _
  rw [spent_eq]
  rcases lt_trichotomy k j with h|rfl|h
  · simp [h,h.le]
  · simp
  simp [h.not_gt,h.not_ge,h.ne']

lemma after_post (s : ℝ) : (after f j).post s = last (j.val+1) (f.dur s) := by
  ext k
  simp only [post,Pi.sub_apply,after_pre,last]
  change f.dur s k - _ = _
  split_ifs <;> first | omega | simp

lemma after_speed :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k, radial (after f j).pre s k =
      if k ≤ j then f.speed s k else 0 := by
  filter_upwards [(after f j).regular.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    f.dur_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hp hd k
  rw [radial_component hp.differentiableAt,speed,radial_component hd.differentiableAt]
  by_cases hk : k ≤ j
  · simp only [after_pre,ite_eq_left hk]
  simp [after_pre,hk,radial]

lemma after_part :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ h : f.moving.Regular i X (f.center s),
      (f.extended s h).part j = (s,radial (after f j).pre s) := by
  filter_upwards [after_speed f j] with s hs h
  change (s,(0:Times n)) + (∑ k, if k ≤ j then f.speed s k • ((0:ℝ),unit k) else 0) = _
  apply Prod.ext
  · simp [Prod.fst_sum,apply_ite Prod.fst]
  ext k
  simp only [Prod.snd_add,Prod.snd_sum,zero_add,hs]
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · split <;> simp [unit_apply]
  · intro l _ hl
    split <;> simp [unit_apply,hl.symm]
  simp

end Visit
end Hierarchy.Family
end STLC3
