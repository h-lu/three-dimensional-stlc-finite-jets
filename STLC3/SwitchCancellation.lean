/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchTerms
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

variable {d e : Value tiny} 


def cross (S : Spot) (Y W : Space → Space) := S.vx Y*S.vy W - S.vy Y*S.vx W

lemma cancel_plane (hs : S.spin Y ≠ 0) (W : Space → Space) :
    S.Cancel Y W (S.cross Y W / S.spin Y) (-S.spin W / S.spin Y) 1 := by
  constructor <;> field_simp <;> unfold cross spin <;> ring

lemma Frozen.spin_bound (h : S.Frozen Y d R) (hb : S.Basic) : d*S.spin Y ≲ₐ S.x*S.y := by
  rw [spin,mul_sub,mul_left_comm d S.dx,← mul_assoc d S.dy,mul_right_comm]
  exact (hb.xrate.1.mul h.y).sub (h.x.mul hb.yrate.1)

lemma Frozen.cross (h : S.Frozen Y d R) (g : S.Frozen W e R) :
    d*e*S.cross Y W ≲ₐ S.x*S.y := by
  rw [Spot.cross,mul_sub]
  convert (h.x.mul g.y).sub (g.x.mul h.y) using 1
  ring

theorem Frozen.feasible (h : S.Frozen Y d R) (g : S.Frozen W 1 R)
    (hb : S.Basic) (hd : d ≲ₐ 1) (hs : S.x*S.y ≲ₐ d*S.spin Y) :
    S.Feasible Y W R := by
  have hn := mul_ne_zero hb.xp.ne' hb.yp.ne'
  have hne : d*S.spin Y ≠ 0 := fun he => hn (Dominated.zero (he ▸ hs))
  obtain ⟨hd',hm⟩ := mul_ne_zero_iff.mp hne
  have hh := g.spin_bound hb
  rw [one_mul] at hh
  have hc := h.cross g
  rw [mul_one] at hc
  have hσ : S.cross Y W ≲ₐ 1*S.spin Y := by
    rw [one_mul]
    exact (hc.trans hs).remove_left hd'
  have ha : -S.spin W/S.spin Y ≲ₐ d := (Dominated.neg_left.mpr (hh.trans hs)).div hm
  refine ⟨_,_,1,cancel_plane hm W,hσ.div hm,ha.trans hd,same _,.inr (same _),?_⟩
  exact ((ha.mul_right 1).mul_right _).trans (h.bracket g)

end Spot
end FastSector

end STLC3
