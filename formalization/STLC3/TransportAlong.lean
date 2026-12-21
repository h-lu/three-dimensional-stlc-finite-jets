/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportTangent
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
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


lemma pairing_rate (hr : HasDerivAt (fun s => (R s).v) ((R t).D (Q t).v) t)
    (hp : HasDerivAt (fun s => (B s).p) ((B t).dotP (Q t) + w • (B t).p) t) :
    HasDerivAt (fun s => (B s).val (R s))
      ((B t).pair (Q t) (R t) + w*(B t).val (R t)) t := by
  convert! hp.clm_apply hr using 1
  simp [pair,bracket,dotP,val]
  ring

/-- Time equations for the parameter tangent and covector on an
extended open segment. The factor w is the logarithmic rate of its duration. -/
structure Along (B : ℝ → Point) (Q : ℝ → Jet) (t w : ℝ) (H L : Hess) : Prop where
  frame : Change B t (Q t).v ((Q t).D (B t).J + w • (Q t).v)
  velocity : HasDerivAt (fun s => (Q s).v) ((Q t).D (Q t).v) t
  dual : HasDerivAt (fun s => (B s).p) ((B t).dotP (Q t)) t
  dualRate : HasDerivAt (fun s => (B s).dp) ((B t).dotDP (Q t) L w) t
  linear : HasDerivAt (fun s => (B s).E.D) (H (Q t).v) t
  spatial : HasDerivAt (fun s => (Q s).D) (L (Q t).v) t

namespace Along
variable (h : Along B Q t w H L)
include h

lemma a_rate : HasDerivAt (fun s => (B s).a (Q s)) ((B t).dotA (Q t) (Q t) w) t :=
  h.frame.first_rate h.velocity

lemma b_rate : HasDerivAt (fun s => (B s).b (Q s)) ((B t).dotB (Q t) (Q t) w) t :=
  h.frame.second_rate h.velocity

lemma P_rate : HasDerivAt (fun s => (B s).P) (-(B t).F (Q t)) t := by
  convert! h.dual.clm_apply h.frame.reference using 1
  simp [F,pair,bracket,dotP]
  ring

lemma z_rate : HasDerivAt (fun s => (B s).z) (-(B t).p ((Q t).D (B t).e)) t := by
  convert! h.dual.clm_apply h.frame.fixed using 1
  simp [dotP]

lemma θ_rate : HasDerivAt (fun s => (B s).θ) ((B t).dotθ (Q t)) t := by
  convert! h.P_rate.fun_div h.z_rate h.frame.now.nz using 1
  rw [dotθ,θ]
  have hz := h.frame.now.nz
  field_simp
  ring

lemma U_rate : HasDerivAt (fun s => (B s).U) ((B t).dotU (Q t)) t := by
  convert! h.frame.reference.sub (h.θ_rate.smul h.frame.fixed) using 1
  simp [dotU]

lemma ell_rate : HasDerivAt (fun s => (B s).ell (Q s)) ((B t).dotEll (Q t) H L w) t := by
  convert! ((h.dual.clm_comp h.spatial).sub
    (h.a_rate.smul (h.dual.clm_comp h.linear))).add (h.b_rate.smul h.dualRate) using 1
  unfold dotEll
  abel

lemma G_rate : HasDerivAt (fun s => (B s).G (Q s)) ((B t).dotG (Q t) H L w) t :=
  h.ell_rate.clm_apply h.U_rate

lemma S_rate (ha : (B t).a (Q t) ≠ 0) :
    HasDerivAt (fun s => (B s).S (Q s)) ((B t).dotS (Q t) H L w) t := by
  convert! h.G_rate.fun_div h.a_rate ha using 1
  rw [dotS,S]
  field_simp

end Along
end Point
end Transport
end STLC3
