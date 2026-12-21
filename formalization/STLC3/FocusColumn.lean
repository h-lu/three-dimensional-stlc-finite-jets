/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FocusRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open MonotoneChart Transport Transport.Sheet
variable {w : PlaneWeight} {t L : ℕ} {s : ℝ} {v u : Space}

def ray (w : PlaneWeight) (v : Space) : Space := (w.x*v.1,w.y*v.2.1,0)

lemma ray_det (w : PlaneWeight) (F : Frame) (q y : Space) :
    Turn.det (view F (w.ray q)) (view F y) = w.x * wind (w.ratio w.y) q y := by
  have hx : (w.x:ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  rw [view_det]
  unfold ray wind ratio
  dsimp only
  field_simp

lemma view_eq {F : Frame} {u v : Space} (hx : u.1 = v.1) (hy : u.2.1 = v.2.1) :
    view F u = view F v := by
  ext i
  fin_cases i
  · exact (view_first _ _).trans (hx.trans (view_first _ _).symm)
  exact (view_second _ _).trans (hy.trans (view_second _ _).symm)

end FastSector.PlaneWeight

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

lemma column_limit :
    Tendsto (fun s => view F (column f C j w L s)) (tiny : Filter ℝ)
      (𝓝 (view F (w.ray ((focus N₀).q 0)))) := by
  have hu := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hx := ((N₀.x.lead hu).euler w.positive).scaled.mono_left tiny_le
  have hy := ((N₀.y.lead hu).euler w.ypos).scaled.mono_left tiny_le
  simp only [smul_eq_mul,← div_eq_inv_mul] at hx hy
  have ht := hx.prodMk_nhds (hy.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  apply ((view F).continuous.continuousAt.tendsto.comp ht).congr'
  exact Eventually.of_forall fun _ => view_eq rfl rfl

end Record
end Hierarchy.Family

end STLC3
