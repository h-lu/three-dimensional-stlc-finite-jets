/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitTangent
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

variable {f}
namespace Visit
variable (w : f.Visit)

open SecondOrder
variable {j : Fin n}

/-- At a switch, more than one slot can satisfy this relation. -/
def AtSlot (j : Fin n) : Prop := ∀ᶠ s in 𝓝[>] (0:ℝ), Divided j (w.pre s) (w.post s)
lemma at_index : w.AtSlot w.index := w.chosen.mono fun _ hs => hs.2.2

lemma pre_limit : Tendsto (fun s => (w.pre s,f.start (w.base s))) (𝓝 0) (𝓝 0) := by
  simpa only [w.init,w.start_zero,Prod.zero_eq_mk] using
    (w.regular.prod w.start_analytic).continuousAt.tendsto

lemma slot_shift (hj : w.AtSlot j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ),
      f.surface (f.center (w.base s) + r • ((0:ℝ),unit j)) =
        flow i X (w.post s,flow i X (w.pre s+r • unit j,f.start (w.base s))) := by
  have hh := w.split_limit.eventually (divided_flow i X j).eventually_nhds
  filter_upwards [hj,hh.filter_mono nhdsWithin_le_nhds] with s hs he
  have ht := (along_tendsto (w.pre s) (unit j)).prodMk_nhds
    (tendsto_const_nhds (x := (w.post s,f.start (w.base s))))
  filter_upwards [ht.eventually he] with r hr
  have hd : Divided j (w.pre s+r • unit j) (w.post s) := by
    refine ⟨?_,hs.2⟩
    intro k hk
    simp [hs.1 k hk,unit_apply,hk.ne']
  have hx := hr hd
  rw [add_right_comm,w.full] at hx
  simpa only [surface,center,Times.Chart.finish,moving,Prod.mk_add_mk,Prod.smul_mk,
    smul_zero,add_zero,flow] using hx.symm

lemma pre_deriv (hj : w.AtSlot j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt
      (fun r : ℝ => flow i X (w.pre s+r • unit j,f.start (w.base s)))
      (X.vertex (i j) (w.q s)) 0 := by
  filter_upwards [hj,(w.pre_limit.eventually (time_deriv i X j)).filter_mono nhdsWithin_le_nhds,
    w.q_limit.eventually (push_id i X (X.vertex (i j)))] with s hs hd hp
  have he : column i X j (w.pre s,w.q s) = X.vertex (i j) (w.q s) := by
    simp only [column,tailTime,hs.left,hp]
  rw [← he]
  exact hd

lemma slot_value (hj : w.AtSlot j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.p s (X.vertex (i j) (w.q s)) =
      f.covector (w.base s) (fderiv ℝ f.surface (f.center (w.base s)) (0,unit j)) := by
  have ht := (w.post_analytic.prod w.q_analytic).continuousAt.tendsto
  rw [w.post_zero,w.q_zero] at ht
  filter_upwards [w.slot_shift hj,w.pre_deriv hj,w.right.eventually f.moving_regular,
    (ht.eventually (flow_analytic i X).eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
    with s he hd hm ha
  have hh := along_deriv (show AnalyticAt ℝ f.surface (f.center (w.base s)) from hm.analytic)
    ((0:ℝ),unit j)
  have hu := (hasDerivAt_const (0:ℝ) (w.post s)).prodMk hd
  have hx : HasFDerivAt (flow i X) (fderiv ℝ (flow i X) (w.post s,w.q s))
      (w.post s,flow i X (w.pre s+(0:ℝ) • unit j,f.start (w.base s))) := by
    rw [zero_smul,add_zero]; exact ha.differentiableAt.hasFDerivAt
  have hz := hx.comp_hasDerivAt (0:ℝ) (f := fun r => (w.post s,flow i X (w.pre s+r • unit j,f.start (w.base s)))) hu
  have hy := hh.unique (hz.congr_of_eventuallyEq he)
  rw [hy,w.p_apply]

theorem slot_price (hj : w.AtSlot j) (hl : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.p s (X.vertex (i j) (w.q s)) = -f.toll (w.base s) j := by
  filter_upwards [w.slot_value hj,w.right.eventually f.moving_slots] with s he hh
  exact he.trans (hh _ hl)

end Visit
end Hierarchy.Family
end STLC3
