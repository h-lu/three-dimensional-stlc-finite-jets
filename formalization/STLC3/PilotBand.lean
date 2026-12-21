/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PilotError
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

variable {D : β → Row} {a f e : β × ℝ → ℝ} {p : β × ℝ → Pair}


lemma Near.horizontal_variation (h : Near V D a p) (hd : Region V D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V Pair,
      let t := a (z.1,z.2.1)
      let x := (p (z.1,z.2.1)).2
      |(D z.1).margin t x - (D z.1).margin t (x+z.2.2)| ≤ C*|z.2.2| ∧
      |(D z.1).drive t x - (D z.1).drive t (x+z.2.2)| ≤ C*|z.2.2| := by
  have ht := pack_fst V ℝ ℝ
  have hv := pack_snd V ℝ ℝ
  have hp := h.reparam ht (pack_input ht (Eventually.of_forall fun _ => rfl))
  have h₀ := hp.adjusted hd (pack_const V Pair (0:ℝ)) tendsto_const_nhds
  have h₁ := hp.adjusted hd hv (pack_input hv (Eventually.of_forall fun _ => rfl))
  obtain ⟨C,hC,hc⟩ := h₀.gains h₁ hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with z hz
  simpa [Row.adjusted,Row.margin,Row.drive,Row.horizontalGain,Row.verticalGain,
    Prod.norm_def,Real.norm_eq_abs] using hz

namespace Pilot
variable (P : Pilot V D a p f) (E : Correction V D a p e)
include P E


lemma margin : ∀ᶠ z in box V ℝ, ∀ w ∈ uIcc 0 (e z),
    3/4*(D z.1).fee < (D z.1).margin (a z) ((p z).2+w) := by
  obtain ⟨C,hC,hc⟩ := P.horizontal_variation P.regular
  have hv := interval_box (b := Prod.fst) (a := Prod.snd) (l := box V ℝ) tendsto_fst
    tendsto_snd tendsto_const_nhds E.small hc
  have hh := relative_bound (C := C) (P.relative E) (tendsto_fst.eventually P.fee)
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [hv,hh,P.safe] with z hv hh hs w hw
  have ht : |w| ≤ |e z| := by simpa using Real.dist_left_le_of_mem_uIcc hw
  have h : |(D z.1).margin (a z) (p z).2 - (D z.1).margin (a z) ((p z).2+w)| <
      1/8*(D z.1).fee :=
    ((hv w hw).1.trans (mul_le_mul_of_nonneg_left ht hC.le)).trans_lt hh
  linarith only [(abs_lt.mp h).2,hs.2]

lemma inside : ∀ᶠ z in box V ℝ, (corrected D a p e z).2 ∈ (D z.1).band (a z) ∧
    3/4*(D z.1).fee < (D z.1).margin (a z) (corrected D a p e z).2 := by
  filter_upwards [P.margin E,P.band,P.safe] with z hz hb hs
  exact ⟨hb.stay (a := 0) (b := e z) (g := fun w => (p z).2+w)
    (by simpa using hs.1) (continuous_const.add continuous_id).continuousOn hz,
    hz _ right_mem_uIcc⟩

end Pilot
end Comparison
end STLC3
