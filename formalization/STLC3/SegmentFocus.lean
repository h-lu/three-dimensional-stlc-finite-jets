/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensVertical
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
open PlaneWeight Visit Transport.Sheet
variable {w : PlaneWeight} {t L : ℕ}

namespace Record
variable (N₀ : (f.record C j).Normalized F w t L)

def focus (N₀ : (f.record C j).Normalized F w t L) : Focus C w t L where
  q s := (f.record C j).pos F w t L (s,1)
  analytic := (N₀.pos_an (right_mem_Icc.mpr zero_le_one)).comp
    (f := fun s => (s,1)) (analyticAt_id.prod analyticAt_const)
  height := N₀.hz _ (right_mem_Icc.mpr zero_le_one)
  positive := w.ypos.trans_le N₀.size
  time := N₀.time

lemma loc_after (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (s : ℝ) :
    (f.record C j).loc F (s,1) = C.read ((after f j).q s) := by
  rw [Record.loc,f.last_state]

lemma after_limit (f : Family B D F i X univ K) (j : Fin n) :
    Tendsto (after f j).q (tiny : Filter ℝ) (𝓝 0) := by
  simpa only [f.last_state] using Record.limit f j 1

lemma site_eq : ∀ᶠ s in tiny,
    (focus N₀).site (s,0) = C.read ((after f j).q s) := by
  filter_upwards [(fixed_limit 1).eventually (N₀.chart (right_mem_Icc.mpr zero_le_one))] with s hs
  rw [Focus.site_eq,map_zero,add_zero,← loc_after]
  exact hs

lemma start : ∀ᶠ s in tiny, (focus N₀).φ (s,0) = (after f j).q s := by
  filter_upwards [site_eq N₀,(after_limit f j).eventually C.return_state] with s he hh
  rw [Focus.φ,Function.comp_apply,he,hh]

def spatial (s : ℝ) := fderiv ℝ (fun x => (focus N₀).φ (s,x)) 0

lemma spatial_eq : ∀ᶠ s in tiny, ∀ v : Space,
    spatial N₀ s v = fderiv ℝ C.write (C.read ((after f j).q s)) (w.D 0 L s v) := by
  filter_upwards [site_eq N₀, (C.read_limit.comp (after_limit f j)).eventually
    C.write_an.eventually_analyticAt] with s he ha v
  have hd := (focus N₀).spatial s 0 (by rw [he]; exact ha)
  rw [spatial,hd.fderiv,ContinuousLinearMap.comp_apply,he]

lemma vertical_direction : ∀ᶠ s in tiny, ∀ v : Space, view F v = 0 →
    ∃ u : ℝ, spatial N₀ s v = u • C.normal ((after f j).q s) := by
  filter_upwards [spatial_eq N₀] with s he v hv
  refine ⟨s^L*v.2.2,?_⟩
  rw [he,D_full,view_vertical hv]
  simp [Lens.normal,← map_smul]

end Record
end Hierarchy.Family

end STLC3
