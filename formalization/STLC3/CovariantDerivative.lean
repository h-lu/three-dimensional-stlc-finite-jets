/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoefficientChange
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

/-- First derivative of a bracket, written with the second derivatives
in the order used in the time calculation (symmetric for C² fields). -/
def commutator (E V : Jet) (H L : Hess) : Jet :=
  ⟨bracket E V,L E.v - H V.v + V.D.comp E.D - E.D.comp V.D⟩

lemma commutator_D (E V : Jet) (H L : Hess) (x : State) :
    (commutator E V H L).D x =
      L E.v x - H V.v x + V.D (E.D x) - E.D (V.D x) := by simp [commutator]


namespace Point
variable {A : Point} {V W K : Jet} {x : State} {r u w : ℝ}


def dotP (A : Point) (V : Jet) : Axis := -(A.p.comp V.D)
def dotDP (A : Point) (V : Jet) (L : Hess) (w : ℝ) : Axis :=
  -(A.dp.comp V.D) - A.p.comp (L A.J) - w • A.p.comp V.D

def dotθ (A : Point) (V : Jet) := (-A.F V + A.θ*A.p (V.D A.e))/A.z
def dotU (A : Point) (V : Jet) := A.E.D V.v - A.dotθ V • A.e
def nabU (A : Point) (V : Jet) := A.dotU V - V.D A.U

def dotEll (A : Point) (V : Jet) (H L : Hess) (w : ℝ) : Axis :=
  (A.dotP V).comp V.D + A.p.comp (L V.v) -
    (A.dotA V V w • A.p.comp A.E.D +
      A.a V • ((A.dotP V).comp A.E.D + A.p.comp (H V.v))) +
    (A.dotB V V w • A.dp + A.b V • A.dotDP V L w)

def nabEll (A : Point) (V : Jet) (H L : Hess) : Axis :=
  A.dotEll V H L 0 + (A.ell V).comp V.D

def dotG (A : Point) (V : Jet) (H L : Hess) (w : ℝ) :=
  A.dotEll V H L w A.U + A.ell V (A.dotU V)

def dotS (A : Point) (V : Jet) (H L : Hess) (w : ℝ) :=
  (A.dotG V H L w - A.S V*A.dotA V V w)/A.a V

lemma nabU_eq (A : Point) (V : Jet) :
    A.nabU V = -bracket A.E V - A.dotθ V • A.e + A.θ • V.D A.e := by
  rw [nabU,dotU,U,map_sub,map_smul,bracket]
  module

lemma nabG (A : Point) (V : Jet) (H L : Hess) :
    A.dotG V H L 0 = A.nabEll V H L A.U + A.ell V (A.nabU V) := by
  simp only [dotG,nabEll,nabU,add_apply,ContinuousLinearMap.comp_apply,map_sub]
  ring

namespace Valid
variable (h : A.Valid)
include h

lemma nabU_zero (V : Jet) : A.p (A.nabU V) = 0 := by
  rw [nabU_eq,map_add,map_sub,map_neg,map_smul,map_smul,smul_eq_mul,smul_eq_mul,dotθ]
  change -A.F V - _ / A.z * A.z + _ = 0
  rw [div_mul_cancel₀ _ h.nz]
  ring

lemma nabU_eval (V : Jet) :
    A.ell V (A.nabU V) =
      (-A.π (bracket A.E V)+A.θ*A.π (V.D A.e))*A.G V +
      (-A.ψ (bracket A.E V)+A.θ*A.ψ (V.D A.e))*(A.ell V A.J-A.p A.J/A.z*A.ell V A.e) := by
  rw [h.general,h.nabU_zero,nabU_eq]
  simp only [map_add,map_sub,map_neg,map_smul,smul_eq_mul,h.leftZ,h.rightZ,G]
  ring

lemma hess (V : Jet) (L : Hess) (x : State) :
    A.p (L V.v x) = A.a V*A.p (L A.E.v x) + A.b V*A.p (L A.J x) +
      A.c V*A.p (L A.e x) := by
  conv_lhs => rw [h.decomp V]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]

lemma nabEll_eq (V : Jet) (H L : Hess) (x : State) :
    A.nabEll V H L x = A.a V*A.p ((commutator A.E V H L).D x) +
      A.c V*A.p (L A.e x) + A.dotB V V 0*A.dp x - A.dotA V V 0*A.p (A.E.D x) := by
  simp only [nabEll,dotEll,dotP,dotDP,add_apply,sub_apply,neg_apply,smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,ell_apply,commutator_D,map_sub,map_add]
  rw [h.hess V L x]
  ring

end Valid
end Point
end Transport
end STLC3
