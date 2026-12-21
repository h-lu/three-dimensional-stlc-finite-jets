/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SplitAmounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma Slack.transfer (h : Slack x y z) (ha : a-x ≪ₐ z) (hb : b-y ≪ₐ z) : Slack a b z :=
  h.adjust ha.reverse hb.reverse

lemma Faint.scaled_sub (h : x-y ≪ₐ z) (g : a ≲ₐ 1) : a*x-a*y ≪ₐ z := by
  rw [← mul_sub]
  exact Faint.unit_mul g h

omit [IsStrictOrderedRing R] in
lemma Faint.opp (h : x-y ≪ₐ z) : -x - -y ≪ₐ z := by
  rw [neg_sub_neg]
  exact h.reverse

lemma Equivalent.sub_small (h : x ∼ₐ y) (hy : y ≲ₐ z) : x-y ≪ₐ z := h.error.trans hy

lemma common_three (hx : x ≲ₐ v) (hy : y ≲ₐ v) (hz : z ≲ₐ v)
    (hx' : x ≲ₐ w) (hy' : y ≲ₐ w) (hz' : z ≲ₐ w) :
    ∃ a, x ≲ₐ a ∧ y ≲ₐ a ∧ z ≲ₐ a ∧ a ≲ₐ v ∧ a ≲ₐ w :=
  ⟨|x|+|(|y|+|z|)|,left_abs _ _,(left_abs _ _).trans (right_abs _ _),
    (right_abs _ _).trans (right_abs _ _),hx.sum_bound (hy.sum_bound hz),
    hx'.sum_bound (hy'.sum_bound hz')⟩

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N : Value tiny}

namespace Close
variable (h : S.Close D N)
include h

lemma ax (T : Value tiny) : S.ax T = D.ax T := by rw [Spot.ax,Spot.ax,ordX_eq h.radial.size]

lemma ay (T : Value tiny) : S.ay T = D.ay T := by rw [Spot.ay,Spot.ay,ordY_eq h.lateral.size]

lemma contest (ht : T*C.d₀ i D ≲ₐ R) (hm : M*C.l₀ j D ≲ₐ R) :
    S.contest C i j T M - D.contest C i j T M ≪ₐ R := by
  rw [Spot.contest,Spot.contest,h.ax,h.ay]
  apply Faint.scaled_sub _ (scalar_size tiny C.ε)
  rw [sub_sub_sub_comm]
  exact ((((h.coord C (j,false)).mul_left M).sub_small hm).scaled_sub
    (D.ax_size T)).sub ((((h.coord C (i,true)).mul_left T).sub_small ht).scaled_sub (D.ay_size T))

lemma drive (hg : P.G D ≲ₐ R) (hm : M*C.l₀ j D ≲ₐ R) :
    S.drive P j M - D.drive P j M ≪ₐ R := by
  rw [Spot.drive,Spot.drive,add_sub_add_comm]
  exact (((h.profile P).sub_small hg).scaled_sub (scalar_size _ _)).opp.add
    ((((h.coord C (j,false)).mul_left M).sub_small hm).scaled_sub (scalar_size _ _))

end Close
end Spot
end FastSector

end STLC3
