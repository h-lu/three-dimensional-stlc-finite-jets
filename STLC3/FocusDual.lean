/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FocusColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}

def rowForm (p : Space) : Space →L[ℝ] ℝ :=
  p.1 • fst3 + p.2.1 • snd3 + p.2.2 • trd3

lemma rowForm_apply (p v : Space) : rowForm p v = dot3 p v := by
  simp [rowForm,dot3,fst3,snd3,trd3,mul_comm]

lemma rowForm_cont : Continuous rowForm := by unfold rowForm; fun_prop

end Transport.Sheet

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}
open MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ}
open PlaneWeight Visit Transport.Sheet
variable {w : PlaneWeight} {t L : ℕ}

namespace Record
variable (N₀ : (f.record C j).Normalized F w t L)

lemma dual_eq : ∀ᶠ s in tiny,
    (s^L)⁻¹ • ((after f j).p s).comp (spatial N₀ s) =
      rowForm ((f.record C j).cov F w L (s,1)) := by
  filter_upwards [tiny_pos,spatial_eq N₀,(C.read_limit.comp (after_limit f j)).eventually C.write_eq,
    (fixed_limit 1).eventually (N₀.row (right_mem_Icc.mpr zero_le_one))]
    with s hs he hc hd
  apply ContinuousLinearMap.ext
  intro v
  change (s^L)⁻¹ * ((after f j).p s (spatial N₀ s v)) = _
  simp only [Function.comp_apply] at hc
  rw [rowForm_apply,he,hc,← f.last_dual j s,← f.last_state j s]
  have hh := hd v
  conv_lhs at hh =>
    simp only [record,Sheet.convertSheet,Lens.χ,Function.comp_apply,one_smul,
      ContinuousLinearMap.comp_apply]
  rw [hh,inv_mul_cancel_left₀ (pow_ne_zero _ hs.ne')]

lemma dual_limit :
    Tendsto (fun s => (s^L)⁻¹ • ((after f j).p s).comp (spatial N₀ s)) (tiny : Filter ℝ)
      (𝓝 (rowForm ((f.record C j).cov F w L (0,1)))) :=
  ((rowForm_cont.tendsto _).comp (N₀.along_cov (right_mem_Icc.mpr zero_le_one))).congr'
    (Filter.EventuallyEq.symm (dual_eq N₀))

end Record
end Hierarchy.Family

end STLC3
