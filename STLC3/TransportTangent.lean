/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Analysis.Calculus.Deriv.Inv
public import STLC3.TransportShift
public import STLC3.TransportDerivative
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

def hessian (V : Field) (x : State) : Hess := fderiv ℝ (fderiv ℝ V) x

lemma jet_bracket {E V : Field} {x : State} (he : AnalyticAt ℝ E x)
    (hv : AnalyticAt ℝ V x) :
    jet (VectorField.lieBracket ℝ E V) x =
      commutator (jet E x) (jet V x) (hessian E x) (hessian V x) := by
  refine congrArg (Jet.mk (bracket (jet E x) (jet V x))) ?_
  have hh := (hv.fderiv.differentiableAt.hasFDerivAt.clm_apply
    he.differentiableAt.hasFDerivAt).sub (he.fderiv.differentiableAt.hasFDerivAt.clm_apply
      hv.differentiableAt.hasFDerivAt)
  change fderiv ℝ ((fun y => fderiv ℝ V y (E y))-(fun y => fderiv ℝ E y (V y))) x = _
  rw [hh.fderiv]
  apply ContinuousLinearMap.ext
  intro y
  simp only [jet,hessian,sub_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [(hv.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) |>.eq y (E x),
      (he.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) |>.eq y (V x)]
  module

lemma bracket_jet (E V : Field) (x : State) (k : ℕ) :
    bracket (jet E x) (jet (ad E V k) x) = ad E V (k+1) x := (ad_apply E V k x).symm



namespace Point
variable {A : Point} {V W K : Jet} {x : State} {r u w : ℝ}

variable {B : ℝ → Point} {Q R : ℝ → Jet} {v j : State} {t : ℝ} {H L : Hess}


structure Change (B : ℝ → Point) (t : ℝ) (v j : State) : Prop where
  valid : ∀ᶠ s in 𝓝 t, (B s).Valid
  reference : HasDerivAt (fun s => (B s).E.v) ((B t).E.D v) t
  tangent : HasDerivAt (fun s => (B s).J) j t
  fixed : HasDerivAt (fun s => (B s).e) 0 t
  first : DifferentiableAt ℝ (fun s => (B s).π) t
  second : DifferentiableAt ℝ (fun s => (B s).ψ) t

lemma constant_pairing {D : ℝ → Axis} {d : Axis} {q : ℝ → State} {u : State}
    (hd : HasDerivAt D d t) (hq : HasDerivAt q u t) (c : ℝ)
    (h : ∀ᶠ s in 𝓝 t, D s (q s) = c) : d (q t) = -D t u := by
  have hh : HasDerivAt (fun s => D s (q s)) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq h
  exact eq_neg_of_add_eq_zero_left ((hd.clm_apply hq).unique hh)

namespace Change
variable (h : Change B t v j)
include h

lemma now : (B t).Valid := h.valid.self_of_nhds

lemma row {D : ℝ → Axis} (hd : DifferentiableAt ℝ D t) (l m : ℝ)
    (h₁ : ∀ᶠ s in 𝓝 t, D s (B s).E.v = l) (h₂ : ∀ᶠ s in 𝓝 t, D s (B s).J = m)
    (h₃ : ∀ᶠ s in 𝓝 t, D s (B s).e = 0)
    (hq : HasDerivAt (fun s => (Q s).v) ((Q t).D v) t) :
    HasDerivAt (fun s => D s (Q s).v)
      (D t ((Q t).D v) - (B t).a (Q t)*D t ((B t).E.D v) - (B t).b (Q t)*D t j) t := by
  have hE := constant_pairing hd.hasDerivAt h.reference l h₁
  have hJ := constant_pairing hd.hasDerivAt h.tangent m h₂
  have he := constant_pairing hd.hasDerivAt h.fixed 0 h₃
  convert hd.hasDerivAt.clm_apply hq using 1
  rw [h.now.eval (deriv D t) (Q t),hE,hJ,he,map_zero]
  ring

lemma first_rate (hq : HasDerivAt (fun s => (Q s).v) ((Q t).D v) t) :
    HasDerivAt (fun s => (B s).a (Q s)) ((B t).da (Q t) v j) t :=
  h.row h.first 1 0 (h.valid.mono fun _ g => g.left) (h.valid.mono fun _ g => g.leftJ)
    (h.valid.mono fun _ g => g.leftZ) hq

lemma second_rate (hq : HasDerivAt (fun s => (Q s).v) ((Q t).D v) t) :
    HasDerivAt (fun s => (B s).b (Q s)) ((B t).db (Q t) v j) t :=
  h.row h.second 0 1 (h.valid.mono fun _ g => g.right) (h.valid.mono fun _ g => g.rightJ)
    (h.valid.mono fun _ g => g.rightZ) hq

end Change
end Point
end Transport
end STLC3
