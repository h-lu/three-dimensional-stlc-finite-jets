/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnequalHeights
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

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i false T)
include h

variable {K c : ℝ}

lemma speed_gap (hj : (j,false) ∈ P₀.roles) (hk : C.Room K c)
    (he : scalar tiny K*T < M) (ho : V.height i = V.height j) :
    scalar tiny c*(T*C.l₀ i S) < M*C.l₀ j S := by
  have hh := hk.compare (h.valid.speed h.member) (h.valid.speed hj) h.pos he
  have ht := mul_lt_mul_of_pos_right hh (div_pos h.yp (pow_pos h.xp (V.height i)))
  rw [C.l_eq,C.l_eq,ho]
  rw [C.speed_v,C.speed_v,ho] at ht
  convert ht using 1 <;> ring

lemma distinct (hj : (j,false) ∈ P₀.roles) (hk : C.Room K 2)
    (he : scalar tiny K*T < M) (hp : T ≍ₐ M) :
    ¬ T*C.l₀ i S ∼ₐ M*C.l₀ j S := by
  intro hh
  have hz : scalar tiny 2 = 2 := rfl
  have hu := h.speed_gap hj hk he (h.equal_order hj hp hh.size)
  rw [hz] at hu
  exact hh.not_double (mul_pos h.pos h.positive) hu.le

end Charged
end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {N : Value tiny}


structure Joint (S D : Spot) (P₀ : Pattern C) (i j : Label m) (T M N : Value tiny) : Prop where
  left : S.VBound P₀ i T N
  right : D.VBound P₀ j M N
  close : S.Close D 0
  different : ¬ T*C.l₀ i S ∼ₐ M*C.l₀ j D

lemma VBound.joint (h : S.VBound P₀ i T N) (hd : D.Charged P₀ j false M)
    (hc : S.Close D 0) (hp : T ≍ₐ M) {K : ℝ} (hk : C.Room K 2)
    (he : scalar tiny K*T < M) : S.Joint D P₀ i j T M N :=
  ⟨h,h.next hd hc,hc,fun heq => h.toCharged.distinct hd.member hk he hp
    (heq.trans ((hc.coord C (j,false)).symm.mul_left M))⟩

end Spot
end FastSector

end STLC3
