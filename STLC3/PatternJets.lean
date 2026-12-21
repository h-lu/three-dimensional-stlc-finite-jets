/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PatternBound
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

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}

namespace Pattern
variable (P : Pattern C)


def Entry (S : Spot) (d : Label m × Bool) :=
  (support (C.G d.1)).Nonempty → ∃ a, First (support (C.G d.1)) a S.x S.y

def Scaled (S : Spot) (d : Label m × Bool) (f : ℝ × ℝ → ℝ) (c : ℝ) :=
  C.unit d S * S.atPlane f - scalar tiny c * P.G S ≪ₐ P.G S

def index (d : Label m × Bool) := P.key - V.shift d

lemma scaled (h : S.Basic) (ht : P.Leads S.x S.y) (hd : d ∈ P.roles)
    (hs : Entry (C := C) S d) : P.Scaled S d (C.G d.1) (P.main d) := by
  have he := Faint.unit_mul (scalar_size tiny (C.speed d)⁻¹) (P.raw h ht hd hs)
  rw [mul_sub,← mul_assoc,← mul_assoc,show scalar tiny (C.speed d)⁻¹ =
    (scalar tiny (C.speed d))⁻¹ from rfl,← div_eq_inv_mul,← div_eq_inv_mul] at he
  exact he

lemma Scaled.bound {P : Pattern C} {f : ℝ × ℝ → ℝ} {c : ℝ} (he : P.Scaled S d f c) :
    C.unit d S * S.atPlane f ≲ₐ P.G S :=
  add_diff (Faint.weak he) ((scalar_size _ _).bounded _)

lemma scaled_main (h : S.Basic) (ht : P.Leads S.x S.y) (hd : d ∈ P.roles)
    (hc : P.main d ≠ 0) :
    V.shift d + P.index d = P.key ∧ S.Shows (C.G d.1) (P.index d) (C.gain P.key d) := by
  have hn := P.main_ne hc
  have hh : P.key ∈ C.joint P.roles := pool_iff.mpr ⟨d,hd,hn⟩
  obtain ⟨a,ha,he⟩ := h.present (A := C.series) (C.G_an d.1)
    (P.nonempty ht (key_ne hh)) hd hn
  have he' : P.index d = a := by rw [index,← ha]; ext <;> simp
  rw [he']
  exact ⟨ha,he⟩

lemma scaled_factor (h : S.Basic) (hn : P.key ≠ 0)
    (ha : V.shift d + e = P.key) {g : ℝ × ℝ → ℝ} {c : ℝ} (hg : S.Shows g e c) :
    P.Scaled S d g (c / C.speed d) := by
  have ht := (hg.read h).mul_left (val (V.shift d) S.x S.y)
  rw [mul_sub,mul_left_comm (val _ _ _) (scalar _ _),← val_add,ha,
    ← P.value h hn,Lens.shift_eq h,mul_right_comm,← mul_assoc (scalar _ _),← sub_mul] at ht
  have he := Faint.unit_mul (scalar_size tiny (C.speed d)⁻¹) (ht.cancel (pow_ne_zero _ h.xp.ne'))
  rw [mul_sub,← mul_assoc,← mul_assoc,show scalar tiny (C.speed d)⁻¹ =
    (scalar tiny (C.speed d))⁻¹ from rfl,← div_eq_inv_mul,← div_eq_inv_mul] at he
  exact he

end Pattern
end FastSector

end STLC3
