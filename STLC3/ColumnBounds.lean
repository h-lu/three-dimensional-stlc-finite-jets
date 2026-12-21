/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CutStep
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {K : ℝ} {U : Set State} (f : Family B D F i X U K)

structure Normalized (Y : ℝ × Times n → State) : Prop where
  analytic : AnalyticAt ℝ Y 0
  one : ∀ᶠ z in 𝓝 (0 : ℝ × Times n), f.covector z.1 (Y z) = 1

def verticalField (F : Frame) (_ : ℝ × Times n) := F.point 0 1

lemma vertical_normalized : f.Normalized (verticalField F) :=
  ⟨analyticAt_const,Eventually.of_forall fun z => by
    simp [covector,Frame.normal,verticalField]⟩

def image (Z : Field) (z : ℝ × Times n) := push i X Z (z.2,f.endState z.1)

def normalizeField (Z : Field) (z : ℝ × Times n) :=
  (f.covector z.1 (f.image Z z))⁻¹ • f.image Z z

theorem image_normalized {Z : Field} (hZ : AnalyticAt ℝ Z 0)
    (hn : f.covector 0 (Z 0) ≠ 0) : f.Normalized (f.normalizeField Z) := by
  have ha : AnalyticAt ℝ (f.image Z) 0 := (push_analytic i X hZ).comp_of_eq
    ((analytic_snd _).prod (f.end_analytic.comp (f := Prod.fst) (x := (0:ℝ × Times n)) (analytic_fst _))) (Prod.ext rfl f.end_zero)
  have he : f.image Z 0 = Z 0 := by
    unfold image
    rw [Prod.fst_zero,end_zero]
    exact (push_id i X Z).self_of_nhds
  have hh := analytic_eval (f.covector_analytic.comp (f := Prod.fst)
    (x := (0 : ℝ × Times n)) (analytic_fst _)) ha
  have hp : f.covector (0:ℝ × Times n).1 (f.image Z 0) ≠ 0 := by rwa [he]
  refine ⟨(hh.inv hp).fun_smul ha,?_⟩
  filter_upwards [hh.continuousAt.eventually_ne hp] with z hz
  rw [normalizeField,map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hz

def columnK (Y : ℝ × Times n → State) (s : ℝ) (j : Fin n) := atCut Y f.dur s (j.val+1)

def rowK (s : ℝ) (j : Fin n) := row i X (f.covector s) (f.dur s,f.endState s) j

lemma row_analytic (j : Fin n) : AnalyticAt ℝ (fun s => f.rowK s j) 0 := by
  have ha := (column_analytic i X j).fderiv.comp_of_eq (f.dur_analytic.prod f.end_analytic)
    (Prod.ext f.dur_zero f.end_zero)
  let R := (ContinuousLinearMap.compL ℝ State (Times n × State) State).flip
    (ContinuousLinearMap.inr ℝ _ _)
  exact ((ContinuousLinearMap.compL ℝ State State ℝ).analyticAt_bilinear _).comp
    (f.covector_analytic.prod ((R.analyticAt _).comp ha))

lemma row_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, ‖f.rowK s j‖ ≤ C := by
  let C := ∑ j, ‖f.rowK 0 j‖ + 1
  have h₀ : 0 ≤ C := by unfold C; positivity
  refine ⟨C,h₀,eventually_all.mpr fun j => ?_⟩
  exact (f.row_analytic j).continuousAt.tendsto.norm.eventually_le_const
    ((Finset.single_le_sum (f := fun k => ‖f.rowK 0 k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans_lt (lt_add_one _))

variable {f} {Y : ℝ × Times n → State}

theorem Normalized.bounds (h : f.Normalized Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j,
      ‖f.columnK Y s j‖ ≤ C ∧ ‖increment (atCut Y f.dur s) j‖ ≤ C * f.speed s j ∧
        f.covector s (f.columnK Y s j) = 1 := by
  obtain ⟨C,hC,hb⟩ := step_bounds f.dur_analytic f.dur_zero h.analytic
  obtain ⟨_,_,ht⟩ := f.speed_bound
  refine ⟨2*C,by positivity,eventually_all.mpr ?_⟩
  intro j
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,ht,
    ((last_limit f.dur_analytic f.dur_zero (j.val+1)).eventually h.one).filter_mono
      nhdsWithin_le_nhds] with s hs hl hh
  obtain ⟨h₁,h₂⟩ := hs j
  obtain ⟨h₃,h₄,_,_⟩ := hl j
  refine ⟨h₁.trans (by linarith),h₂.trans ?_,hh⟩
  rw [abs_of_nonneg h₃,mul_comm 2 C,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ hC

end Hierarchy.Family
end STLC3
