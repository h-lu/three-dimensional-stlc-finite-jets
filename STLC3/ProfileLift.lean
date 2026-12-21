/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionEquation
import Mathlib.Topology.PartitionOfUnity

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Superposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {t : UnitTime} {f : E × ℝ → ℝ}

def clip (E : Type*) [NormedAddCommGroup E] (t : UnitTime) (r : ℝ) :
    C(UnitTime,E × ℝ) :=
  ⟨fun s => (0,max (-r) (min r (s.val-t.val))), by fun_prop⟩

omit [NormedSpace ℝ E] in
lemma clip_norm {r : ℝ} (hr : 0 ≤ r) (t : UnitTime) : ‖clip E t r‖ ≤ r := by
  apply (ContinuousMap.norm_le _ hr).mpr
  intro s
  simp only [clip,ContinuousMap.coe_mk,Prod.norm_def,norm_zero,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨hr,le_max_left _ _,neg_le_self hr,min_le_left _ _⟩

lemma local_lift (hf : AnalyticAt ℝ f (p,t.val)) :
    ∃ U : Set UnitTime, IsOpen U ∧ t ∈ U ∧
      ∃ g : E → C(UnitTime,ℝ), AnalyticAt ℝ g p ∧
        ∀ᶠ x in 𝓝 p, ∀ s ∈ U, g x s = f (x,s.val) := by
  have hh : AnalyticAt ℝ (fun z : E × ℝ => f ((p,t.val) + z)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨V,hV,he⟩ := analytic UnitTime hh
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp (hV.eventually_analyticAt.and he)
  let c := clip E t (r/2)
  let L : E × ℝ →L[ℝ] C(UnitTime,E × ℝ) := ContinuousLinearMap.const ℝ UnitTime
  let w := fun x : E => L (x-p,0) + c
  have hw : AnalyticAt ℝ w p :=
    ((L.analyticAt _).comp ((analyticAt_id.sub analyticAt_const).prod analyticAt_const)).add
      analyticAt_const
  have hm : w p ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    simpa [w,c,← Prod.zero_eq_mk] using (clip_norm (E := E) (half_pos hr).le t).trans_lt (half_lt_self hr)
  refine ⟨ball t (r/2),isOpen_ball,mem_ball_self (half_pos hr),V ∘ w,
    (hu _ hm).1.comp hw,?_⟩
  filter_upwards [hw.continuousAt.eventually (isOpen_ball.mem_nhds hm)] with x hx s hs
  have hd : |s.val-t.val| < r/2 := by
    rw [← Real.dist_eq]; exact hs
  obtain ⟨hd₁,hd₂⟩ := abs_lt.mp hd
  rw [Function.comp_apply,(hu _ hx).2 s]
  have hw' : w x s = (x-p,s.val-t.val) := by
    change (x-p,(0:ℝ)) + (0,max (-(r/2)) (min (r/2) (s.val-t.val))) = _
    simp [min_eq_right hd₂.le,max_eq_right hd₁.le]
  simp [hw',add_sub_cancel]

theorem profile (h : ∀ t : UnitTime, AnalyticAt ℝ f (p,t.val)) :
    ∃ F : E → C(UnitTime,ℝ), AnalyticAt ℝ F p ∧
      ∀ᶠ x in 𝓝 p, ∀ s : UnitTime, F x s = f (x,s.val) := by
  classical
  choose U ho hm g hg he using fun t => local_lift (h t)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun t _ => mem_iUnion.mpr ⟨t,hm t⟩)
  have hc : (univ : Set UnitTime) ⊆ ⋃ t : S, U t := by
    intro t ht
    obtain ⟨u,hu,ht'⟩ := mem_iUnion₂.mp (hS ht)
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,ht'⟩
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun t : S => U t)
    (fun t => ho t) hc
  refine ⟨fun x => ∑ t : S, w t * g t x,?_,?_⟩
  · exact Finset.analyticAt_fun_sum (f := fun t : S => fun x => w t * g t x) _
      (fun t _ => analyticAt_const.mul (hg t))
  filter_upwards [eventually_all.mpr (fun t : S => he t)] with x hx s
  have h₁ : ∑ t : S, w t s = 1 := by
    simpa [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ s)
  rw [ContinuousMap.sum_apply]
  calc
    _ = ∑ t : S, w t s * f (x,s.val) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [ContinuousMap.mul_apply]
      by_cases hn : w t s = 0
      · rw [hn,zero_mul,zero_mul]
      rw [hx t s (hw t (subset_tsupport _ hn))]
    _ = _ := by rw [← Finset.sum_mul,h₁,one_mul]

end Superposition
end STLC3
