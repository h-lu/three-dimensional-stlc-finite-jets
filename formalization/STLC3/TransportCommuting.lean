/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Analysis.Calculus.Deriv.Inv
public import STLC3.TransportAlong
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport

namespace Point
variable {A : Point} {V W K : Jet} {x : State} {r u w : ℝ}

variable {B : ℝ → Point} {Q R : ℝ → Jet} {v j : State} {t : ℝ} {H L : Hess}

namespace Along
variable (h : Along B Q t w H L)
include h


variable {f : ℝ → ℝ}

lemma nonzero (hf : HasDerivAt f (-w) t) (hr : 1+f t*(B t).b (Q t) ≠ 0) :
    ∀ᶠ s in 𝓝 t, 1+f s*(B s).b (Q s) ≠ 0 :=
  (continuousAt_const.add (hf.continuousAt.mul h.b_rate.continuousAt)).eventually_ne hr

lemma move_J (hf : HasDerivAt f (-w) t) :
    HasDerivAt (fun s => ((B s).move (Q s) (f s)).J)
      ((Q t).D ((B t).move (Q t) (f t)).J + (0:ℝ) • (Q t).v) t := by
  convert! h.frame.tangent.add (hf.smul h.velocity) using 1
  simp only [move,map_add,map_smul]
  module

lemma move_dp (hf : HasDerivAt f (-w) t) :
    HasDerivAt (fun s => ((B s).move (Q s) (f s)).dp)
      (((B t).move (Q t) (f t)).dotDP (Q t) L 0) t := by
  convert! h.dualRate.sub (hf.smul (h.dual.clm_comp h.spatial)) using 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [move,dotDP,dotP,sub_apply,add_apply,neg_apply,smul_apply,
    ContinuousLinearMap.comp_apply,map_add,map_smul,smul_eq_mul]
  ring

/-- Time from the selected point is the second coordinate. Derivatives
in these coordinates commute, so the new logarithmic time rate is zero. -/
lemma commuting (hf : HasDerivAt f (-w) t) (hr : 1+f t*(B t).b (Q t) ≠ 0) :
    Along (fun s => (B s).move (Q s) (f s)) Q t 0 H L := by
  refine ⟨⟨?_,h.frame.reference,h.move_J hf,h.frame.fixed,?_,?_⟩,
    h.velocity,h.dual,h.move_dp hf,h.linear,h.spatial⟩
  · filter_upwards [h.frame.valid,h.nonzero hf hr] with s hs hn
    exact move_valid hs hn
  · have hd := differentiableAt_const (x := t) (c := (1:ℝ)) |>.add
      (hf.differentiableAt.mul h.b_rate.differentiableAt)
    exact h.frame.first.sub (((hf.differentiableAt.mul h.a_rate.differentiableAt).div
      hd hr).smul h.frame.second)
  · have hd := differentiableAt_const (x := t) (c := (1:ℝ)) |>.add
      (hf.differentiableAt.mul h.b_rate.differentiableAt)
    exact (hd.inv hr).smul h.frame.second

lemma S_invariant (ha : (B t).a (Q t) ≠ 0) (hr : 1+r*(B t).b (Q t) ≠ 0) :
    (B t).dotS (Q t) H L w = ((B t).move (Q t) r).dotS (Q t) H L 0 := by
  let f := fun s : ℝ => r-w*(s-t)
  have hf : HasDerivAt f (-w) t := by
    simpa [f] using (((hasDerivAt_id' t).sub_const t).const_mul w).const_sub r
  have he : f t = r := by simp [f]
  have hn : 1+f t*(B t).b (Q t) ≠ 0 := he.symm ▸ hr
  have hm := h.commuting hf hn
  have hp : ((B t).move (Q t) (f t)).a (Q t) ≠ 0 := by
    rw [move_actual hn]
    exact div_ne_zero ha hn
  have hs := hm.S_rate hp
  rw [← he]
  apply (h.S_rate ha).unique
  apply hs.congr_of_eventuallyEq
  filter_upwards [h.nonzero hf hn] with s hs'
  exact (move_S hs').symm

end Along
end Point
end Transport
end STLC3
