/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateBounds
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

def rateD (D : Track) (p : Pair) :=
  deriv (fun y => D.rate (p.1,y)) p.2

namespace Strip
variable (S : Strip V T)
include S

/-- The F factor compensates for the small denominator at the
critical point. The signed height gap may vanish. -/
theorem vertical :
    ∃ g : β × Pair → ℝ, Pack V g ∧ ∀ᶠ z in box V Pair,
      (T z.1).F * rateD (T z.1) z.2 = (T z.1).gap * g z := by
  have hf := S.near.vertical S.regular S.regular.clock
  have hg := S.near.vertical S.regular S.regular.vertical
  refine ⟨_,S.ratio.1.mul (hg.sub (S.rate_pack.mul hf)),?_⟩
  filter_upwards [S.near.regular S.regular.clock,S.near.regular S.regular.vertical,
    pack_analytic S.level,S.critical,S.moving] with z hf hg hc hs hn
  have he := (T z.1).derivative z.2 hc.differentiableAt hf.differentiableAt
    hg.differentiableAt hn hs
  let A := Comparison.vertical ((T z.1).g z.2.1) ((T z.1).point z.2) -
    (T z.1).rate z.2 * Comparison.vertical ((T z.1).f z.2.1) ((T z.1).point z.2)
  change (T z.1).clock z.2 * rateD (T z.1) z.2 = (T z.1).gap * A at he
  change _ = (T z.1).gap * ((T z.1).F/(T z.1).clock z.2 * A)
  rw [mul_left_comm,← he,← mul_assoc,div_mul_cancel₀ _ hn]

lemma vertical_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ i in V, ∀ t : ℝ, |t| < δ →
      ∀ v w : ℝ, |v| < δ → |w| < δ →
        |(T i).F * ((T i).rate (t,v) - (T i).rate (t,w))| ≤
          C*|(T i).gap * (v-w)| := by
  obtain ⟨g,hg,he⟩ := S.vertical
  obtain ⟨C,hC,hb⟩ := pack_bounded hg
  obtain ⟨δ,hδ,hh⟩ := box_bound (he.and (hb.and (pack_analytic S.rate_pack)))
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hh] with i hi t ht v w hv hw
  let a := T i
  let f := fun y => a.F*a.rate (t,y)
  let d := fun y => a.F * rateD a (t,y)
  let X := Ioo (-δ) δ
  have h (y : ℝ) (hy : y ∈ X) : HasDerivAt f (d y) y ∧ ‖d y‖ ≤ C*|a.gap| := by
    obtain ⟨he,hb,ha⟩ := hi (t,y) (by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_lt ht (abs_lt.mpr hy))
    have hr : AnalyticAt ℝ (fun s => a.rate (t,s)) y :=
      ha.comp_of_eq (f := fun s => (t,s)) (analyticAt_const.prod analyticAt_id) rfl
    refine ⟨hr.differentiableAt.hasDerivAt.const_mul _,?_⟩
    change d y = a.gap * g (i,t,y) at he
    rw [he,Real.norm_eq_abs,abs_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hh := (convex_Ioo (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := d) (fun x hx => (h x hx).1.hasDerivWithinAt)
    (fun x hx => (h x hx).2) (abs_lt.mp hw) (abs_lt.mp hv)
  rw [mul_sub,abs_mul (T i).gap,← mul_assoc]
  exact hh

end Strip
end Comparison
end STLC3
