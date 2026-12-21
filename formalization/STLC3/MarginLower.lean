/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RowVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}


def Track.actual (D : Track) (p : Pair) : Pair := (D.H p.1,D.C p)

lemma Track.distance (D : Track) (p : Pair) :
    ‖D.point p - D.actual p‖ = |D.diff p| := by
  simp [Track.point,Track.actual,Track.diff,Prod.norm_def,Real.norm_eq_abs]

lemma Track.residual (D : Track) (p : Pair) (hf : D.F ≠ 0) (hn : D.clock p ≠ 0) :
    D.toRow.verticalGain p.1 (D.point p) =
      D.fee - D.clock p / D.F * D.mismatch p := by
  have h := D.identity p.1 p.2 hn
  rw [Track.mismatch,← mul_assoc,div_mul_cancel₀ _ hf,Row.verticalGain]
  simp only [Prod.mk.eta] at h
  linarith only [h]

namespace Strip
variable (S : Strip V T)
include S

lemma actual_near :
    Near V (rows T) (fun z : β × Pair => z.2.1) (fun z => (T z.1).actual z.2) := by
  have hp := (pack_comp S.regular.height S.near.time S.near.small).prod S.level
  apply Near.of_center S.regular S.near.time hp (Eventually.of_forall fun _ => rfl)
  have ht := (tendsto_const_nhds (x := (0:ℝ)) (f := (V : Filter β))).prodMk_nhds S.centre_close
  exact ht.congr' (Eventually.of_forall fun _ => by
    ext <;> simp [eval,Row.graph,rows])

lemma margin_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in box V Pair,
      let D := T z.1
      D.fee - K*|D.diff z.2| ≤ D.toRow.margin z.2.1 (D.C z.2) := by
  obtain ⟨C,hC,hc⟩ := S.mismatch
  obtain ⟨L,hL,hl⟩ := S.near.gains S.actual_near S.regular
  have hn := S.normalized.2.eventually
    (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2))
  refine ⟨2*C+L,by positivity,?_⟩
  filter_upwards [hc,hl,hn,tendsto_fst.eventually S.nonzero,S.moving] with z he hv ht hf hm
  let D := T z.1
  have hg : |D.toRow.verticalGain z.2.1 (D.point z.2) - D.toRow.margin z.2.1 (D.C z.2)| ≤
      L * ‖D.point z.2 - D.actual z.2‖ := hv.1
  rw [D.distance,D.residual _ hf hm] at hg
  have hr : D.clock z.2/D.F ∈ Ioo 0 2 := ht
  have hb := mul_le_mul_of_nonneg_left he.2 hr.1.le
  have h₂ := mul_le_mul_of_nonneg_right hr.2.le (mul_nonneg hC.le (abs_nonneg (D.diff z.2)))
  change D.fee - _ ≤ _
  linarith only [(abs_le.mp hg).2,hb,h₂]

end Strip
end Comparison
end STLC3
