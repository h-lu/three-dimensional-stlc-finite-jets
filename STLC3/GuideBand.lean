/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandBarrier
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

variable {v u : β × ℝ → ℝ}

lemma relative_bound {l : Filter α} {f a : α → ℝ} {C ε : ℝ}
    (hf : Tendsto (fun z => f z / a z) l (𝓝 0))
    (ha : ∀ᶠ z in l, 0 < a z) (he : 0 < ε) :
    ∀ᶠ z in l, C*|f z| < ε*a z := by
  have hl := hf.abs.const_mul C
  filter_upwards [hl.eventually_lt_const (by simpa using he),ha] with z hz hp
  rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_lt_iff₀ hp] at hz
  exact hz

def Track.safe (D : Track) (p : Pair) :=
  D.C p ∈ D.toRow.band p.1 ∧ 7/8*D.fee < D.toRow.margin p.1 (D.C p)

namespace VPath
variable (P : VPath V T v) (S : Strip V T)
include P S

theorem good : ∀ᶠ z in box V ℝ, (T z.1).safe (guide T v z) := by
  obtain ⟨K,hK,hk⟩ := S.margin_lower
  have h₁ := interval_box (b := Prod.fst) (l := box V ℝ)
    tendsto_fst (a := paramTime T) S.F_pack.2 (S.ref_pack.2.comp S.time_limit)
    (pack_input P.packed P.start) (hk.and (pack_analytic S.level))
  have h₂ := relative_bound (C := K) (P.error S) (tendsto_fst.eventually S.fee)
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [h₁,h₂,S.time_limit.eventually S.lift_ref,
    S.time_limit.eventually S.band,S.time_limit.eventually S.choice,
    tendsto_fst.eventually S.fee] with z h₁ h₂ he hb ht hf
  let D := T z.1
  let t := paramTime T z
  let g := fun w => D.C (t,w)
  let I := uIcc (D.ref t) (v z)
  have h : ∀ w ∈ I, 7/8*D.fee < D.toRow.margin t (g w) := by
    intro w hw
    have hh : D.fee - K*|D.diff (t,w)| ≤ D.toRow.margin t (g w) := (h₁ w hw).1
    have h' : K*|D.diff (t,w)| < 1/8*D.fee :=
      (mul_le_mul_of_nonneg_left (D.diff_between he hw) hK.le).trans_lt h₂
    linarith only [hh,h']
  refine ⟨hb.stay (g := g) (a := D.ref t) ht.1 ?_ ?_,h _ right_mem_uIcc⟩
  · intro w hw
    have ha : AnalyticAt ℝ D.C (t,w) := (h₁ w hw).2
    exact (ha.continuousAt.comp (f := fun a => (t,a))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  intro w hw
  exact (mul_lt_mul_of_pos_right (by norm_num : (3:ℝ)/4 < 7/8) hf).trans (h w hw)

lemma distance : ∀ᶠ z in box V ℝ,
    |along T v Track.C z - (T z.1).A (paramTime T z)| ≤ width T (z.1,paramTime T z) := by
  filter_upwards [P.good S,S.time_limit.eventually S.band] with z hg hb
  exact hb.distance hg.1

end VPath
end Comparison
end STLC3
