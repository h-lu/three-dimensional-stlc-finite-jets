/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotDifferential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

namespace Regular
variable (h : B.Regular u)
include h

lemma Z_slope (t : ℝ → ℝ) (k : ℕ) (hw : AnalyticAt ℝ W 0) :
    along tiny (fun s => B.slope (B.Z W t k) (path u s)) =
      (B.atArc u).σ^k*(B.atArc u).pair (B.active u) (B.probe W t (k+1) u) := by
  apply along_eq.mpr
  filter_upwards [h.atPoint,h.field_scaled t hw] with s hs he
  exact B.slope_eq hs.nonzero (hs.Z k he)

lemma a_slope (t : ℝ → ℝ) (hw : AnalyticAt ℝ W 0) :
    along tiny (fun s => B.slope (B.coefficient W t) (path u s)) =
      (B.atArc u).dotA (B.active u) (B.sample W t u) (B.rate u) := by
  apply along_eq.mpr
  filter_upwards [h.atPoint,h.field_scaled t hw] with s hs he
  exact B.slope_eq hs.nonzero (hs.coefficient he)

end Regular

namespace Bounds
variable (h : B.Bounds u)
include h

lemma S_slope :
    along tiny (fun s => B.slope B.S (path u s)) =
      (B.atArc u).dotS (B.active u) (B.bend u) (B.curve u) (B.rate u) := by
  apply along_eq.mpr
  filter_upwards [h.atPoint,along_pos.mp h.positive] with s hs he
  exact B.slope_eq hs.nonzero (hs.S he.ne')

theorem admits (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hl : ∀ i, ∀ j : Fin n, B.Level u (Y i) (d i) j.val) :
    (B.band Y d n).Admits (path u) := by
  refine ⟨(B.moved u).a (B.active u)/(B.atArc u).σ,?_,?_⟩
  · have he := h.offset.ratio
    have hs := h.core.lower.le
    simp only [Function.comp_def,band,along_div,along_mul,along_num]
    exact ⟨div_le_div_of_nonneg_right he.1 hs,div_le_div_of_nonneg_right he.2 hs⟩
  · rintro ⟨i,j⟩
    simp only [Function.comp_def,band,along_add,along_mul,along_div,along_abs,
      e,h.toRegular.Z_slope (d i) j.val (hy i),Z_along,g_along]
    exact h.shift (hy i) (hl i j)

end Bounds
end Slot
end Transport
end STLC3
