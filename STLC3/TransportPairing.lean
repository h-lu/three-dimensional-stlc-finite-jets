/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportPoint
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

namespace Valid
variable (h : A.Valid)
include h


/-- Identity (FK), before multiplying the k-th bracket by its weight. -/
lemma FK (V K : Jet) :
    A.pair V K = A.a V*A.F K + A.b V*A.change K + A.c V*A.p (K.D A.e) - A.ell V K.v := by
  simp only [F,pair,bracket,map_sub,change,ell_apply]
  rw [h.evalD A.p K.D V]
  ring

lemma ellE (V : Jet) :
    A.ell V A.E.v = A.F V + A.b V*A.change A.E + A.c V*A.p (A.E.D A.e) := by
  simp only [F,pair,bracket,map_sub,change,ell_apply]
  rw [h.evalD A.p A.E.D V]
  ring

lemma ellJ (V : Jet) :
    A.ell V A.J = A.change V - A.a V*A.change A.E - A.c V*A.dp A.e := by
  simp only [change,ell_apply,h.eval A.dp V]
  ring

lemma formula (V : Jet) :
    A.G V = A.F V + A.b V*A.change A.E + A.c V*A.p (A.E.D A.e) - A.θ*A.ell V A.e := by
  rw [G,U,map_sub,map_smul,smul_eq_mul,h.ellE V]

/-- At a switch both first variations are computed with the same J and dp. -/
lemma switch (V W : Jet) :
    A.pair V W = A.a V*A.G W - A.a W*A.G V +
      A.b V*A.change W - A.b W*A.change V +
      A.γ V*A.p (W.D A.e) - A.γ W*A.p (V.D A.e) +
      (A.b W*A.γ V - A.b V*A.γ W)*A.dp A.e := by
  rw [pair,bracket,map_sub]
  have h₁ : A.p (W.D V.v) = A.a V * A.p (W.D A.U) +
      A.b V * A.p (W.D A.J) + A.γ V * A.p (W.D A.e) :=
    h.eval_tangent (A.p.comp W.D) V
  have h₂ : A.p (V.D W.v) = A.a W * A.p (V.D A.U) +
      A.b W * A.p (V.D A.J) + A.γ W * A.p (V.D A.e) :=
    h.eval_tangent (A.p.comp V.D) W
  rw [h₁,h₂,G,G,ell_apply,ell_apply,change,change,h.eval_tangent A.dp V,
    h.eval_tangent A.dp W]
  ring

/-- The second switch identity holds everywhere. After normalization
the derivative of the vertical pairing is zero. -/
lemma normalized (hz : A.dp A.e = 0) (V W : Jet) :
    A.pair V W = A.a V*A.F W - A.a W*A.F V +
      A.b V*A.change W - A.b W*A.change V +
      (A.a V*A.b W - A.a W*A.b V)*A.change A.E +
      A.c V*A.p (W.D A.e) - A.c W*A.p (V.D A.e) +
      (A.a V*A.c W - A.a W*A.c V)*A.p (A.E.D A.e) := by
  rw [h.FK V W,h.eval (A.ell V) W,h.ellE,h.ellJ,ell_apply,hz]
  ring

lemma ell_tangent (V K : Jet) :
    A.ell V K.v = A.a K*A.G V + A.b K*A.ell V A.J +
      ((A.val K-A.b K*A.p A.J)/A.z)*A.ell V A.e := h.eval_tangent (A.ell V) K

/-- Transverse direction for the second variation cancels at the switch. -/
lemma cancel (hv : A.a V ≠ 0) (hw : A.a W ≠ 0) (r : ℝ) :
    (r*(A.b W/A.a W-A.b V/A.a V)) • A.J +
      (r/A.a V) • V.v - (r/A.a W) • W.v =
    (r/A.a V*A.c V - r/A.a W*A.c W) • A.e := by
  rw [h.decomp V,h.decomp W,smul_add,smul_add,smul_add,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,
    div_mul_cancel₀ _ hv,div_mul_cancel₀ _ hw]
  module

end Valid
end Point
end Transport
end STLC3
