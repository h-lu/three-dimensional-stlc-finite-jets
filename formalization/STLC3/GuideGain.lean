/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GuideShift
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

lemma pair_small {l : Filter α} {p q : α → Pair} {a : α → ℝ}
    (h₁ : Tendsto (fun z => ((p z).1-(q z).1)/a z) l (𝓝 0))
    (h₂ : Tendsto (fun z => ((p z).2-(q z).2)/a z) l (𝓝 0))
    (ha : ∀ᶠ z in l, 0 < a z) :
    Tendsto (fun z => ‖p z-q z‖/a z) l (𝓝 0) := by
  have hh := h₁.abs.max h₂.abs
  rw [abs_zero,max_self] at hh
  apply hh.congr'
  filter_upwards [ha] with z hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
    abs_of_pos hz, max_div_div_right hz.le]
  rfl

def Track.gain (D : Track) (p : Pair) :=
  D.toRow.horizontalGain p.1 (D.point p) - D.toRow.L p.1

namespace VPath
variable (P : VPath V T v) (S : Thin V T)
include P S


lemma gain_small :
    Tendsto (fun z => along T v Track.gain z / L₀ T z.1) (box V ℝ) (𝓝 0) := by
  let p := fun z => (T z.1).point (guide T v z)
  let q := fun z => (rows T z.1).graph (paramTime T z)
  have hh := pair_small (p := p) (q := q) (a := fun z => L₀ T z.1)
    (P.lift_small S) (P.shift_small S) (tendsto_fst.eventually S.positive)
  have hg := graph_near S.regular S.near.time S.near.small
  obtain ⟨C,_,hc⟩ := S.near.gains hg S.regular
  apply scaled_small (g := fun z => ‖p z-q z‖) (C := C) hh
  filter_upwards [(P.limit S.toStrip).eventually hc] with z hz
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hz.2

lemma coefficient_eq : ∀ᶠ z in box V ℝ,
    coeff T v z = dot (shift T v) z * pace T v z +
      along T v Track.gain z + (T z.1).toRow.L (paramTime T z) := by
  filter_upwards [P.shift_eq S,tendsto_fst.eventually S.nonzero] with z he hn
  rw [he,coeff,sub_mul,mul_assoc]
  have hh : (T z.1).F * pace T v z = along T v Track.clock z :=
    mul_div_cancel₀ _ hn
  rw [hh]
  simp only [along,Track.gain,Row.horizontalGain,Track.clock,Track.speed,guide]
  ring

theorem coefficient :
    Tendsto (fun z => coeff T v z / L₀ T z.1) (box V ℝ) (𝓝 1) := by
  have ht := (S.travel.normalized (S.positive.mono fun _ hi => hi.ne')).2.comp S.time_limit
  have hh := (((P.shift_deriv S).mul (P.clock_ratio S).2).add (P.gain_small S)).add ht
  rw [zero_mul,zero_add,zero_add] at hh
  apply hh.congr'
  filter_upwards [P.coefficient_eq S] with z hz
  rw [hz,add_div,add_div,div_mul_eq_mul_div]
  rfl

end VPath
end Comparison
end STLC3
