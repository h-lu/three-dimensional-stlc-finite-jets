/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideDrive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 


def anchor (D : Leg) (P : Pattern C) (i : Label m) (T : Value tiny) (u w : ℝ) :=
  (D.spot w).P C - scalar tiny (P.share i)*P.transverseScale (D.spot u).x (D.spot w).y -
  scalar tiny (V.height i)*(T*C.heightTime i (D.spot u).x (D.spot w).y)

def force (D : Leg) (P : Pattern C) (i : Label m) (T : Value tiny) (u w : ℝ) :=
  -(scalar tiny ((P.a:ℝ)*P.B i)*P.transverseScale (D.spot u).x (D.spot w).y) +
    scalar tiny (V.height i)*(T*C.heightTime i (D.spot u).x (D.spot w).y)

end Leg
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i false M T)
include L


lemma anchored (hu : u ∈ Icc (0:ℝ) 1) :
    StripRate (D.anchor P i T u) (fun w =>
      -C.sign*(D.time*(D.spot w).Xrate (C.vector i)) - D.force P i T u w * D.logSpeed C i w) := by
  have ha := (L.profile_rate hu).factor (RegularValue.scalar (P.share i))
  have hb := (L.charge_rate hu).factor (RegularValue.scalar (V.height i))
  apply ((L.signed_rate.sub ha).sub hb).rename (fun _ => rfl)
  intro w _
  rw [force,← mul_assoc (scalar tiny (P.share i)),← mul_assoc (scalar tiny (P.share i)),
    P.share_mul]
  ring

lemma offset_eq (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hg : P.G (D.spot v) ≲ₐ R) (ht : T*C.l₀ i (D.spot v) ≲ₐ R) :
    D.anchor P i T u v - P.offset i T (D.spot v) ≪ₐ R ∧
    D.force P i T u v - (D.spot v).drive P i T ≪ₐ R := by
  have hx := L.fix_x hu hv
  have he := (P.transverse_compare (S := D.spot v) hx).error.trans hg
  have hh := ((C.height_compare (S := D.spot v) i hx).error.mul_left T).trans ht
  have hb := Faint.unit_mul (scalar_size tiny (V.height i)) hh
  constructor
  · rw [anchor,Pattern.offset,Pattern.primitive]
    convert (Faint.neg_left.mpr ((Faint.unit_mul (scalar_size tiny (P.share i)) he).add hb)) using 1
    ring
  rw [force,Spot.drive]
  convert (Faint.neg_left.mpr (Faint.unit_mul (scalar_size tiny ((P.a:ℝ)*P.B i)) he)).add hb using 1
  ring

end Phase
end Leg
end FastSector

end STLC3
