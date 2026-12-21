/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnSpeeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Classical Tame.Preparation
variable {x y : Value tiny} {k : ℕ}

def orderAt (x : Value tiny) : ℕ :=
  if h : ∃ n : ℕ, x ≍ₐ grain^n then h.choose else 0

lemma orderAt_eq (h : x ≍ₐ grain^k) : orderAt x = k := by
  have he : ∃ n : ℕ, x ≍ₐ grain^n := ⟨_,h⟩
  rw [orderAt,dite_eq_left he]
  have hh := he.choose_spec.symm.trans h
  exact grain_equal hh.1 hh.2

lemma orderAt_of_size (h : x ≍ₐ y) : orderAt x = orderAt y := by
  by_cases he : ∃ n : ℕ, y ≍ₐ grain^n
  · obtain ⟨n,hn⟩ := he
    exact (orderAt_eq (h.trans hn)).trans (orderAt_eq hn).symm
  have hh : ¬∃ n : ℕ, x ≍ₐ grain^n :=
    fun ⟨n,hn⟩ => he ⟨n,h.symm.trans hn⟩
  rw [orderAt,orderAt,dite_eq_right he,dite_eq_right hh]

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}


def ordX (S : Spot) : ℝ := orderAt S.x
def ordY (S : Spot) : ℝ := orderAt S.y

namespace Basic
variable (h : S.Basic)
include h

lemma xr : 0 < S.ordX ∧ S.dx ∼ₐ scalar tiny S.ordX*S.x ∧ S.x ≍ₐ grain^(orderAt S.x) := by
  obtain ⟨n,hn,he,hh⟩ := analytic_exponent h.x_an (by rw [h.origin]; rfl) h.xp.ne'
  rw [ordX,show orderAt S.x = n from orderAt_eq hh]
  exact ⟨Nat.cast_pos.mpr hn,he,hh⟩

lemma yr : 0 < S.ordY ∧ S.dy ∼ₐ scalar tiny S.ordY*S.y ∧ S.y ≍ₐ grain^(orderAt S.y) := by
  obtain ⟨n,hn,he,hh⟩ := analytic_exponent h.y_an (by rw [h.origin]; rfl) h.yp.ne'
  rw [ordY,show orderAt S.y = n from orderAt_eq hh]
  exact ⟨Nat.cast_pos.mpr hn,he,hh⟩

lemma order_lt : S.ordX < S.ordY := by
  unfold ordX ordY
  apply Nat.cast_lt.mpr
  have hd := h.yr.2.2.2.faint (h.narrow.trans h.xr.2.2.1)
  apply lt_of_le_of_ne (grain_index hd.weak)
  intro he
  rw [he] at hd
  exact unit_of_ne (pow_ne_zero _ grain_pos.ne') hd

end Basic

lemma ordX_eq (hx : S.x ≍ₐ D.x) : S.ordX = D.ordX := congrArg Nat.cast (orderAt_of_size hx)
lemma ordY_eq (hy : S.y ≍ₐ D.y) : S.ordY = D.ordY := congrArg Nat.cast (orderAt_of_size hy)
end Spot
end FastSector

end STLC3
