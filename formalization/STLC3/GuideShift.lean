/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WidthDerivative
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


def shift (T : β → Track) (v : β × ℝ → ℝ) (z : β × ℝ) :=
  along T v Track.C z - (T z.1).A (paramTime T z)

def L₀ (T : β → Track) (i : β) := (T i).toRow.L 0

def pace (T : β → Track) (v : β × ℝ → ℝ) (z : β × ℝ) :=
  along T v Track.clock z / (T z.1).F

def coeff (T : β → Track) (v : β × ℝ → ℝ) (z : β × ℝ) :=
  dot (along T v Track.C) z * pace T v z - along T v Track.speed z

namespace VPath
variable (P : VPath V T v) (S : Thin V T)
include P S


lemma site : Pack V (along T v Track.C) :=
  pack_comp S.level (P.pair S.toStrip).1 (P.pair S.toStrip).2

lemma shift_pack : Pack V (shift T v) :=
  (P.site S).sub (pack_comp S.regular.position S.F_pack.1 S.F_pack.2)

lemma shift_bound : ∀ᶠ z in box V ℝ, |shift T v z| ≤ 2*|width T (z.1,0)| := by
  filter_upwards [P.distance S.toStrip,S.time_limit.eventually S.size.comparable]
    with z hd hc
  exact hd.trans ((le_abs_self _).trans hc.2)

lemma shift_small : Tendsto (fun z => shift T v z / L₀ T z.1) (box V ℝ) (𝓝 0) :=
  scaled_small (g := fun z => width T (z.1,0)) (S.ratio_width.comp tendsto_fst)
    (P.shift_bound S)

lemma shift_deriv : Tendsto (fun z => dot (shift T v) z / L₀ T z.1) (box V ℝ) (𝓝 0) :=
  width_derivative (bulk (P.shift_pack S)) (S.width_pos.mono fun _ hi => hi.ne')
    S.ratio_width (P.shift_bound S)

lemma shift_eq : ∀ᶠ z in box V ℝ,
    dot (shift T v) z = dot (along T v Track.C) z -
      deriv (T z.1).A (paramTime T z) * (T z.1).F := by
  filter_upwards [pack_analytic (P.site S),S.time_limit.eventually (pack_analytic S.regular.position)]
    with z h₁ h₂
  have hd : HasDerivAt (fun t => paramTime T (z.1,t)) (T z.1).F z.2 :=
    by simpa [paramTime] using (hasDerivAt_id' z.2).const_mul (T z.1).F
  exact (h₁.differentiableAt.hasDerivAt.sub
    (h₂.differentiableAt.hasDerivAt.comp z.2 hd)).deriv

lemma lift_small :
    Tendsto (fun z => along T v Track.diff z / L₀ T z.1) (box V ℝ) (𝓝 0) :=
  product_zero (b := fun z => (T z.1).fee) (P.error S.toStrip)
    (S.ratio_fee.comp tendsto_fst) (tendsto_fst.eventually (S.fee.mono fun _ hi => hi.ne'))

lemma clock_ratio : Pack V (pace T v) ∧ Tendsto (pace T v) (box V ℝ) (𝓝 1) :=
  ⟨pack_comp S.normalized.1 (P.pair S.toStrip).1 (P.pair S.toStrip).2,
    S.normalized.2.comp (P.limit S.toStrip)⟩

end VPath
end Comparison
end STLC3
