/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotOrder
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

variable {V' : View H}

lemma size_same (V' : View H) (i : Label m) (hx : D.x ≍ₐ S.x) : D.size V' i ≍ₐ S.size V' i := by
  rw [size,size]
  cases V'.order i with
  | none => exact comparable_self _
  | some k => exact hx.pow k

lemma Radial.shift (h : S.Radial V i) (hx : D.x ≍ₐ S.x) (hy : D.y ≍ₐ S.y) : D.Radial V i :=
  ⟨h.1,(hx.1.mul (size_same V i hx).1).faint (h.2.trans hy.2)⟩

lemma Lateral.shift (h : S.Lateral V i) (hx : D.x ≍ₐ S.x) (hy : D.y ≍ₐ S.y) : D.Lateral V i :=
  ⟨h.1,hy.1.faint (h.2.1.trans (hx.2.pow _)),fun hh =>
    hy.1.faint ((h.2.2 hh).trans (hx.2.mul (hx.2.pow _)))⟩

namespace Pivot
variable (h : S.Pivot P e)
include h

lemma shifted_role {τ : Bool} (hi : (i,τ) ∈ P.roles) (hx : D.x ≍ₐ S.x) (hy : D.y ≍ₐ S.y) :
    D.Role (V.pivot e) (i,τ) := by
  cases τ
  · exact (h.vertical_new hi).shift (hx.trans h.x_size.symm) (hy.trans h.y_size.symm)
  exact (h.horizontal_new hi).shift (hx.trans h.x_size.symm) (hy.trans h.y_size.symm)

lemma passive_bound (hi : S.Passive V i) :
    (S.slide C e).size (V.pivot e) i ≲ₐ S.y := by
  have ht := h.toBasic.planar.axis_bounds C h.valid.ready i
  have hu : |S.floor.size V i|+(|S.floor.y|+|S.floor.z|) ≲ₐ S.y :=
    (Dominated.abs_left.mpr hi.2.weak).add (abs_sum (same _) (no_size _))
  have hs := h.change_speed (T := 1) i
    (by rw [one_mul]; exact h.toBasic.planar.vx_slow C hi.1)
    (by rw [one_mul]; exact ht.1.trans hu) (by rw [one_mul]; exact ht.2.trans hu)
  rw [one_mul,one_mul] at hs
  exact h.plane.axis_major (C.pivot e) h.valid.ready _ h.y_size.1 h.z_bound
    (add_diff hs.weak (ht.1.trans hu))

lemma passive_new (hi : S.Passive V i)
    (hh : S.y ≪ₐ S.size (V.pivot e) i ∨ S.size (V.pivot e) i ≪ₐ S.y)
    (hx : D.x ≍ₐ S.x) (hy : D.y ≍ₐ S.y) : D.Passive (V.pivot e) i := by
  have ht := (size_same (V.pivot e) i h.x_size).2.trans (h.passive_bound hi)
  exact ⟨hi.1,(size_same (V.pivot e) i hx).1.faint
    ((hh.resolve_left (fun hu => hu.not_ge (fun he => h.yp.ne' (hu.weak.trans
      (by rw [he])).zero) ht)).trans hy.2)⟩

lemma valid_new {Q : Pattern (C.pivot e)} (hr : Q.roles = P.roles) : Q.Valid := by
  refine ⟨h.valid.ready,h.valid.flip,hr.symm ▸ h.member,hr.symm ▸ h.valid.carrier,?_,?_⟩
  · intro i hi
    rw [hr] at hi
    rw [C.change_U,mul_left_comm]
    exact mul_pos h.positive (h.valid.radial _ hi)
  intro i hi
  rw [hr] at hi
  exact h.side_pos hi

end Pivot
end Spot
end FastSector

end STLC3
