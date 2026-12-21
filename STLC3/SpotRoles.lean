/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PatternHeight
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


namespace Spot
def Radial (S : Spot) (V : View H) (i : Label m) :=
  X.vertex i 0 ≠ 0 ∧ S.x*S.size V i ≪ₐ S.y

def Lateral (S : Spot) (V : View H) (i : Label m) :=
  V.order i = some (V.height i) ∧ S.y ≪ₐ S.x^(V.height i) ∧
    (X.vertex i 0 ≠ 0 → S.y ≪ₐ S.x*S.x^(V.height i))

def Passive (S : Spot) (V : View H) (i : Label m) :=
  X.vertex i 0 = 0 ∧ S.size V i ≪ₐ S.y

def Role (S : Spot) (V : View H) (d : Label m × Bool) :=
  if d.2 then S.Radial V d.1 else S.Lateral V d.1

lemma Role.small (h : S.Role V d) (hb : S.Basic) :
    Lens.timeScale (V := V) d S ≪ₐ 1 := by
  rcases d with ⟨i,_|_⟩
  · have hh : S.Lateral V i := h
    exact ((show S.y ≪ₐ 1*S.x^(V.height i) by rw [one_mul]; exact hh.2.1).div
      (pow_ne_zero _ hb.xp.ne'))
  exact hb.small

lemma Role.axis (h : S.Role V d) (hb : S.Basic) :
    Lens.timeScale (V := V) d S * S.size V d.1 ≲ₐ S.y := by
  rcases d with ⟨i,_|_⟩
  · have hh : S.Lateral V i := h
    change S.y/S.x^(V.height i)*S.size V i ≲ₐ S.y
    rw [size,hh.1,AxisChoice.size_some,div_mul_cancel₀ _ (pow_ne_zero _ hb.xp.ne')]
  exact (show S.Radial V i from h).2.weak

lemma Role.radial_cost (h : S.Role V d) (hb : S.Basic) (hi : X.vertex d.1 0 ≠ 0) :
    Lens.timeScale (V := V) d S ≲ₐ S.x := by
  rcases d with ⟨i,_|_⟩
  · have hh : S.Lateral V i := h
    exact ((hh.2.2 hi).div (pow_ne_zero _ hb.xp.ne')).weak
  exact same _

lemma Role.unit (h : S.Role V d) (hb : S.Basic) (C : Lens V) (hd : C.speed d ≠ 0) :
    C.unit d S ≪ₐ 1 := (C.unit_size hd _).1.faint (h.small hb)

lemma Role.delay {w₀ : PlaneWeight} (h : S.Role V d) (hw : S.Fits (w := w₀)) (hb : S.Basic) :
    Lens.timeScale (V := V) d S ≲ₐ grain^(V.δ w₀ d.1) := by
  unfold View.δ PlaneWeight.lag
  rcases le_total (w₀.radTime (X.vertex d.1 0 ≠ 0)) (w₀.sideTime (V.order d.1)) with hl|hl
  · rw [max_eq_right hl,PlaneWeight.sideTime]
    cases ho : V.order d.1 with
    | none =>
      simp only [Option.elim,pow_zero]
      exact (h.small hb).weak
    | some k =>
      have ht := h.axis hb
      rw [size,ho,AxisChoice.size_some] at ht
      change _ ≲ₐ grain^(w₀.y-w₀.x*k)
      by_cases he : w₀.x*k ≤ w₀.y
      · apply Dominated.cancel _ (pow_ne_zero (w₀.x*k) grain_pos.ne')
        rw [← pow_add,Nat.sub_add_cancel he,pow_mul]
        exact (((hw.1.2.pow k).mul_left _).trans ht).trans hw.2.1
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),pow_zero]
      exact (h.small hb).weak
  rw [max_eq_left hl]
  by_cases hi : X.vertex d.1 0 ≠ 0
  · rw [w₀.live_time hi]
    exact (h.radial_cost hb hi).trans hw.1.1
  rw [w₀.slow_time hi,pow_zero]
  exact (h.small hb).weak

end Spot
end FastSector

end STLC3
