/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideProfile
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


def logSpeed (D : Leg) (C : Lens V) (i : Label m) (w : ℝ) :=
  D.time*(D.spot w).vy (C.vector i)/(D.spot w).y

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


lemma charge_rate (hu : u ∈ Icc (0:ℝ) 1) :
    StripRate (fun w => T*C.heightTime i (D.spot u).x (D.spot w).y)
      (fun w => T*C.heightTime i (D.spot u).x (D.spot w).y * D.logSpeed C i w) := by
  have hx : RegularValue (D.spot u).x := ⟨_,(L.basic _ hu).x_an,rfl⟩
  have ha := (L.charged _ hu).regular_price
  have hb := (hx.pow (V.height i)).mul (.scalar (C.speed (i,false)))
  have hn := mul_ne_zero (pow_ne_zero (V.height i) (L.basic _ hu).xp.ne')
    (scalar_nonzero (L.valid.speed L.member))
  apply (L.lateral.monomial 1 ha hb hn (fun _ h => (L.basic _ h).yp.ne')).rename
  · intro w
    rw [pow_one,Lens.heightTime,arc_y,mul_div_assoc]
  intro w _
  rw [Nat.cast_one,show scalar tiny 1 = 1 from rfl,one_mul,pow_one,Lens.heightTime,
    arc_y,mul_div_assoc]
  rfl

lemma profile_rate (hu : u ∈ Icc (0:ℝ) 1) :
    StripRate (fun w => P.transverseScale (D.spot u).x (D.spot w).y)
      (fun w => scalar tiny P.b*P.transverseScale (D.spot u).x (D.spot w).y * D.logSpeed C i w) := by
  have hx : RegularValue (D.spot u).x := ⟨_,(L.basic _ hu).x_an,rfl⟩
  by_cases hh : P.key = 0
  · simp only [Pattern.transverseScale,hh,ite_true,mul_zero,zero_mul]
    exact StripRate.of_arc (ArcRate.fixed (a := fun _ => 0) analyticAt_const)
  simp only [Pattern.transverseScale,ite_eq_right hh]
  exact L.lateral.monomial P.b (hx.pow _) (hx.pow _) (pow_ne_zero _ (L.basic _ hu).xp.ne')
    (fun _ h => (L.basic _ h).yp.ne')

lemma signed_rate : StripRate (fun w => (D.spot w).P C)
    (fun w => -C.sign*(D.time*(D.spot w).Xrate (C.vector i))) :=
  (StripRate.of_arc L.first_rate).factor (.scalar (-C.ε))

end Phase
end Leg
end FastSector

end STLC3
