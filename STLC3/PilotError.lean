/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PilotShift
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


def corrected (D : β → Row) (a : β × ℝ → ℝ) (p : β × ℝ → Pair)
    (e : β × ℝ → ℝ) (z : β × ℝ) := (D z.1).adjusted (a z) (p z) (e z)

def drift (D : β → Row) (a : β × ℝ → ℝ) (p : β × ℝ → Pair)
    (e : β × ℝ → ℝ) (z : β × ℝ) :=
  (D z.1).f (a z) (p z) - (D z.1).f (a z) (corrected D a p e z)

lemma Correction.small (E : Correction V D a p e) : Tendsto e (box V ℝ) (𝓝 0) :=
  pack_input E.packed E.start

namespace Pilot
variable (P : Pilot V D a p f) (E : Correction V D a p e)
include P E


lemma near : Near V D a (corrected D a p e) :=
  P.adjusted P.regular E.packed E.small

lemma relative :
    Tendsto (fun z => e z / (D z.1).fee) (box V ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := (P.near E).variation P.toNear P.regular.horizontal
  have hf : ∀ᶠ z in box V ℝ, 0 < (D z.1).fee := tendsto_fst.eventually P.fee
  have hh := relative_bound (C := 1) P.height hf one_pos
  apply error_limit (q := fun z => (D z.1).shiftRate (a z) (p z) (e z)) hC P.fee E.start
  filter_upwards [E.solves,hf,hh,hc] with z hd hf hh hc
  refine ⟨hd,hc.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [corrected,Row.adjusted,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left]
  rw [abs_sub_comm]
  rw [one_mul,one_mul] at hh
  exact max_le (hh.le.trans (le_add_of_nonneg_right (abs_nonneg _)))
    (le_add_of_nonneg_left hf.le)

lemma proximity :
    Tendsto (fun z => ‖p z-corrected D a p e z‖ / (D z.1).fee) (box V ℝ) (𝓝 0) := by
  refine pair_small (p := p) (q := corrected D a p e) (a := fun z => (D z.1).fee)
    P.height ?_ (tendsto_fst.eventually P.fee)
  simpa only [corrected,Row.adjusted,sub_add_cancel_left,sub_add_eq_sub_sub,sub_self,
    zero_sub,neg_div,neg_zero] using (P.relative E).neg

lemma clock_error : Tendsto (fun z => drift D a p e z / (D z.1).fee) (box V ℝ) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := P.variation (P.near E) P.regular.clock
  apply scaled_small (C := C) (g := fun z => ‖p z-corrected D a p e z‖) (P.proximity E)
  filter_upwards [hc] with z hz
  rwa [abs_of_nonneg (norm_nonneg _)]

lemma position_eq : ∀ᶠ z in box V ℝ, HasDerivAt (fun t => (corrected D a p e (z.1,t)).2)
    ((D z.1).a (a z) (corrected D a p e z) + (D z.1).L 0 * f z) z.2 := by
  filter_upwards [P.horizontal,E.solves] with z hz hd
  have hh := hz.add hd
  unfold Row.shiftRate at hh
  rw [add_right_comm,add_sub_cancel] at hh
  exact hh

end Pilot
end Comparison
end STLC3
