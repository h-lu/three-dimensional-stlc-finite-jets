/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrueProject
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

/-- Analytic extension of an entire slot using elapsed time as the
second parameter. Its horizontal sides are not held fixed in s. -/
def strip (z : ℝ × ℝ) : State :=
  endpoint i X (f.start z.1) (Visit.spent j (f.dur z.1) z.2)

def entry (s : ℝ) := headState i X j (f.dur s,f.start s)

lemma entry_analytic : AnalyticAt ℝ (f.entry j) 0 :=
  (head_analytic i X j).comp_of_eq (f.dur_analytic.prod f.start_analytic)
    (Prod.ext f.dur_zero f.start_zero)

lemma entry_zero : f.entry j 0 = 0 := by
  rw [entry,f.dur_zero,f.start_zero]
  exact head_zero _ _ _

lemma strip_params :
    AnalyticAt ℝ (fun z : ℝ × ℝ => (Visit.spent j (f.dur z.1) z.2,f.start z.1)) 0 :=
  (((first_analytic _ _).comp (f.dur_analytic.comp_of_eq (analytic_fst (0:ℝ × ℝ)) rfl)).fun_add
    ((analytic_snd _).fun_smul analyticAt_const)).prod
      (f.start_analytic.comp_of_eq (analytic_fst (0:ℝ × ℝ)) rfl)

lemma strip_analytic : AnalyticAt ℝ (f.strip j) 0 :=
  (flow_analytic i X).comp_of_eq (f.strip_params j)
    (by simp [Visit.spent,f.dur_zero,f.start_zero,Prod.zero_eq_mk])

lemma strip_zero : f.strip j 0 = 0 := by
  simp only [strip,Prod.fst_zero,Prod.snd_zero,Visit.spent,f.dur_zero,f.start_zero,
    first_zero,zero_smul,zero_add]
  exact flow_zero _ _

lemma strip_evolve :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), f.strip j z =
      X.evolve (corner_cube (i j)) z.2 (f.entry j z.1) := by
  have ht := (f.strip_params j).continuousAt.tendsto
  have hz : (Visit.spent j (f.dur 0) 0,f.start 0) = 0 := by
    simp [Visit.spent,f.dur_zero,f.start_zero,Prod.zero_eq_mk]
  simp only [Prod.fst_zero,Prod.snd_zero,hz] at ht
  have hc := (cut_analytic i X j).continuousAt.tendsto
  rw [cut_zero] at hc
  filter_upwards [ht.eventually (split_at i X j),(hc.comp ht).eventually (flow_id i X)]
    with z he hi
  have hh : Times.first j.val (Visit.spent j (f.dur z.1) z.2) =
      Times.first j.val (f.dur z.1) := by
    ext l
    by_cases h : l < j <;> simp [Times.first,Visit.spent_eq,h]
  have hl : Times.last (j.val+1) (Visit.spent j (f.dur z.1) z.2) = 0 := by
    ext l
    by_cases h : j < l
    · simp [Times.last,Visit.spent_eq,h.not_gt,h.ne',h]
    simp [Times.last,h]
  simp only [hl,Function.comp_apply] at he hi
  rw [hi] at he
  simpa only [flow,cutState,headState,hh,Visit.spent_eq,lt_self_iff_false,ite_false,
    ite_true,strip,entry] using he

lemma strip_velocity :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), HasDerivAt (fun u => f.strip j (z.1,u))
      (X.vertex (i j) (f.strip j z)) z.2 := by
  have ht : Tendsto (fun z : ℝ × ℝ => (z.2,f.entry j z.1)) (𝓝 0) (𝓝 0) := by
    have ha : AnalyticAt ℝ (fun z : ℝ × ℝ => (z.2,f.entry j z.1)) 0 :=
      (analytic_snd _).prod ((f.entry_analytic j).comp_of_eq (analytic_fst (0:ℝ × ℝ)) rfl)
    simpa only [Prod.fst_zero,Prod.snd_zero,f.entry_zero,Prod.zero_eq_mk] using ha.continuousAt.tendsto
  filter_upwards [ht.eventually (X.evolve_deriv (corner_cube (i j))),
    (f.strip_evolve j).eventually_nhds] with z hs he
  have hh : Tendsto (fun u => (z.1,u)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [he.self_of_nhds]
  exact hs.congr_of_eventuallyEq (hh.eventually he)

end Hierarchy.Family
end STLC3
