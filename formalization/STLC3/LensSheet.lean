/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetTriples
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
open MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ}

def record (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :=
  (f.segment j).convertSheet C.χ C.ψ 1 1

namespace Record
variable (f : Family B D F i X univ K) (C : Lens V) (j : Fin n)

lemma state (ρ : ℝ) : AnalyticAt ℝ (f.record C j).q (0,ρ) :=
  C.coordinates.toChart.comp_of_eq (f.segment_state _ _) (f.segment_zero _ _)

lemma origin (ρ : ℝ) : (f.record C j).q (0,ρ) = 0 := by
  change C.χ ((f.segment j).q (0,ρ)) = _
  rw [f.segment_zero,C.χ_zero]

lemma dual (ρ : ℝ) : AnalyticAt ℝ (f.record C j).p (0,ρ) :=
  Sheet.dual_analytic (by rw [f.segment_zero]; exact C.coordinates)
    (f.segment_state _ _) (f.segment_dual _ _)

lemma vertical (ρ : ℝ) : (f.record C j).H F (0,ρ) = 1 := by
  simp only [Sheet.H,record,Sheet.convertSheet,f.segment_initial,f.segment_zero,C.χ_zero,one_smul,
    ContinuousLinearMap.comp_apply,C.vertical]
  simp [Frame.ez,covector,Frame.normal]

lemma loc (z : Domain) : (f.record C j).loc F z = C.read ((f.segment j).q z) := by
  simp [Sheet.loc,record,Sheet.convertSheet,Lens.χ]

lemma time (s : ℝ) : (f.record C j).τ s = f.dur s j := div_one _

lemma limit (ρ : ℝ) :
    Tendsto (fun s => (f.segment j).q (s,ρ)) (tiny : Filter ℝ) (𝓝 0) := by
  have ht := (f.segment_state j ρ).continuousAt.tendsto
  rw [f.segment_zero] at ht
  exact ht.comp (tiny_limit.prodMk_nhds tendsto_const_nhds)

lemma solves (hj : f.Live j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    ∀ᶠ s in tiny, (f.record C j).Solves (C.field (i j)) (s,ρ) := by
  have ht := limit f j ρ
  have hc := C.coordinates.toChart.continuousAt.tendsto
  rw [C.χ_zero] at hc
  filter_upwards [ht.eventually C.coordinates.near,
    ht.eventually (C.relates (i j)).eq.eventually_nhds,
    (hc.comp ht).eventually (C.field_an (i j)).eventually_analyticAt,
    (f.segment_solves j hj).filter_mono tiny_le] with s ha hb hd hs
  exact (hs ρ hρ).convert_solves ha one_ne_zero (by rw [one_smul]; exact ⟨ha.toChart,hb⟩) hd

end Record
end Hierarchy.Family

end STLC3
