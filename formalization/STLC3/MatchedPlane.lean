/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotRoles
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

variable {Q : Pattern (C.pivot e)} {d : Label m × Bool}

structure Matched (S : Spot) (P : Pattern C) (e : FastLabel F X) (Q : Pattern (C.pivot e)) :
    Prop extends S.Pivot P e where
  roles : Q.roles = P.roles
  next : (S.slide C e).Report Q
  old : ∀ k, (0,k) ∈ front (support (ground (C.cz e))) → P.G S ≍ₐ S.y^k → P.a = 0
  fresh : ∀ k, (0,k) ∈ front (support (ground (C.cz e))) →
    Q.G (S.slide C e) ≍ₐ S.y^k → Q.a = 0
  indices : P.key ≠ 0 → Q.key ≠ 0 → P.G S ≍ₐ Q.G (S.slide C e) →
    P.a = Q.a ∧ P.b = Q.b

namespace Matched
variable (h : S.Matched P e Q)
include h

lemma approval : Q.Valid := h.valid_new h.roles

lemma lateral_unit (hi : (i,false) ∈ P.roles) :
    (C.pivot e).l₀ i (S.slide C e) ∼ₐ C.l₀ i S := by
  have hh := h.next.l_speed h.approval (i := i) (h.roles.symm ▸ hi)
    (((h.next.unit h.approval (d := (i,false)) (h.roles.symm ▸ hi)).bounded _).trans
      (h.z_bound.trans h.y_size.2))
  have hu := h.v_speed hi
  have he := hh.trans ((show (S.slide C e).y ∼ₐ S.y from h.y).mul_left (-C.sign))
  have hn := hu.size.ne (mul_ne_zero (scalar_nonzero (neg_ne_zero.mpr C.ε_ne)) h.yp.ne')
  exact (he.trans hu.symm).cancel (mul_ne_zero_iff.mp hn).2

lemma radial_unit (i : Label m) :
    (C.pivot e).d₀ i (S.slide C e) ∼ₐ C.d₀ i S := by
  rw [Lens.d_eq,Lens.d_eq,C.change_U,abs_mul,abs_of_pos h.positive]
  have he : scalar tiny (C.stretch e * |C.U i|) =
      scalar tiny (C.stretch e)*scalar tiny |C.U i| := rfl
  rw [he]
  have ht := h.x.div (equivalent_self (scalar tiny (C.stretch e)*scalar tiny |C.U i|))
  rwa [mul_div_mul_left _ _ (scalar_nonzero h.positive.ne')] at ht

lemma time (hd : d ∈ P.roles) :
    (C.pivot e).unit d (S.slide C e) ∼ₐ C.unit d S := by
  rcases d with ⟨i,_|_⟩
  · exact h.lateral_unit hd
  exact h.radial_unit i

lemma rise_bound (hd : d ∈ P.roles) : C.unit d S*S.floor.vz (C.vector d.1) ≲ₐ P.G S :=
  (h.scaled hd).bound

lemma speed_bound (hd : d ∈ P.roles) : C.unit d S*S.floor.vy (C.vector d.1) ≲ₐ S.y := by
  rcases d with ⟨i,_|_⟩
  · have ht := h.toReport.planar.l_speed h.valid hd (by rw [floor_z,mul_zero]; exact no_cost _)
    exact ht.upper.trans (scalar_factor (neg_ne_zero.mpr C.ε_ne) _).1
  exact ((h.valid.d_size hd S).1.mul_right _).trans (h.drift hd).weak

lemma long_bound (hd : d ∈ P.roles) : C.unit d S*S.floor.vx (C.vector d.1) ≲ₐ S.x := by
  rcases d with ⟨i,_|_⟩
  · exact (h.toReport.planar.l_drift h.valid hd).weak
  exact (h.valid.d_size hd S).1.mul_bound (h.toBasic.planar.vx_bound C _)

end Matched
end Spot
end FastSector

end STLC3
