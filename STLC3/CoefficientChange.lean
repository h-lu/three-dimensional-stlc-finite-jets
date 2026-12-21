/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportPairing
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


/-- Derivatives of coordinates along a motion with velocity x and
parameter tangent changing at rate y. -/
def da (A : Point) (W : Jet) (x y : State) :=
  A.π (W.D x) - A.a W*A.π (A.E.D x) - A.b W*A.π y

def db (A : Point) (W : Jet) (x y : State) :=
  A.ψ (W.D x) - A.a W*A.ψ (A.E.D x) - A.b W*A.ψ y

def dotA (A : Point) (V W : Jet) (w : ℝ) := A.da W V.v (V.D A.J + w • V.v)
def dotB (A : Point) (V W : Jet) (w : ℝ) := A.db W V.v (V.D A.J + w • V.v)

namespace Valid
variable (h : A.Valid)
include h

lemma actual (V : Jet) (w : ℝ) :
    A.dotA V V w = A.a V*A.π (bracket A.E V) + A.c V*A.π (V.D A.e) -
      w*A.b V*A.a V := by
  rw [dotA,da,bracket,h.evalD A.π V.D V,map_add,map_smul,smul_eq_mul,map_sub]
  change _ - _ - A.b V * (_ + w*A.a V) = _
  ring

lemma actualB (V : Jet) (w : ℝ) :
    A.dotB V V w = A.a V*A.ψ (bracket A.E V) + A.c V*A.ψ (V.D A.e) -
      w*A.b V*A.b V := by
  rw [dotB,db,bracket,h.evalD A.ψ V.D V,map_add,map_smul,smul_eq_mul,map_sub]
  change _ - _ - A.b V * (_ + w*A.b V) = _
  ring

/-- Formula (dotaW) with the derivative along an arbitrary selection
in the fixed fraction basis. The unknown parameter derivative y of J cancels. -/
lemma variation (V W : Jet) (r w : ℝ) (y : State) :
    (1+r*A.b V)*A.dotA V W w =
      A.a V*A.π (bracket A.E W) +
      A.b V*A.da W (A.J+r • V.v) y - A.b W*A.da V (A.J+r • V.v) y +
      A.c V*A.π (W.D A.e) + (A.a V*A.c W-A.a W*A.c V)*A.π (A.E.D A.e) -
      w*A.b W*A.a V + r*A.b W*A.dotA V V w := by
  simp only [dotA,da,map_add,map_smul,smul_eq_mul,bracket,map_sub]
  rw [h.evalD A.π W.D V,h.evalD A.π A.E.D V,h.evalD A.π A.E.D W]
  change _ = _ + _ - w*A.b W*A.π V.v + _
  ring

end Valid
end Point
end Transport
end STLC3
