/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixDebit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Hinge Param PrefixForm
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ} {j' : Fin n}


section
variable (f : Family B D F i X univ K)

def rowAt (s : ℝ) (j : Fin n) := f.movingRow s j (F.point 0 1)
def lossAt (s : ℝ) (j : Fin n) :=
  (-radial f.covector s - PrefixForm.after (fun y => f.speed s y • f.movingRow s y) j)
    (F.point 0 1)

def rowFee (j : Fin n) := along tiny (fun s => f.rowAt s j)
def rowLoss (j : Fin n) := along tiny (fun s => f.lossAt s j)

lemma rowFee_bound (j : Fin n) : f.rowFee j ≲ₐ 1 := by
  have ha := analytic_eval (f.movingRow_analytic j) (analyticAt_const (v := F.point 0 1))
  simpa only [mag_real,Dominated.abs_left] using! mag_limit (ha.continuousAt.tendsto.comp tiny_limit)

lemma rowLoss_small (j : Fin n) : f.rowLoss j ≪ₐ 1 := by
  apply infinitesimal.mpr
  let g := fun s => -radial f.covector s -
    PrefixForm.after (fun y => f.speed s y • f.movingRow s y) j
  have ha : AnalyticAt ℝ g 0 := by
    refine (radial_analytic f.covector_analytic).neg.fun_sub (Finset.analyticAt_fun_sum _ ?_)
    intro y _
    by_cases hy : j < y
    · simp only [ite_eq_left hy]
      exact (component (radial_analytic f.dur_analytic) y).fun_smul (f.movingRow_analytic y)
    simp only [ite_eq_right hy]
    exact analyticAt_const
  have ht := (analytic_eval ha (analyticAt_const (v := F.point 0 1))).continuousAt.tendsto
  have hz : g 0 = 0 := by simp [g,PrefixForm.after,speed,radial_zero]
  rw [hz,zero_apply] at ht
  exact ht.comp tiny_limit

end
end Hierarchy.Family

end STLC3
