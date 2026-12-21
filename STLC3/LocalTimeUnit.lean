/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalHeightScale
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

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


lemma Fits.unit (hw : S.Fits w) (V : View H) (i : Label m) :
    S.Units V i (V.factor w i) :=
  ⟨V.factor_small w i,((AxisChoice.size_bound _ hw.1.1).mul_left _).trans
    ((V.side_factor w i).trans hw.2.2),fun hi => (V.fast_factor w hi).trans hw.1.2⟩

lemma Units.factor (h : S.Units V i M) (hw : S.Fits w) : M ≲ₐ V.factor w i := by
  rcases w.sharp (X.vertex i 0 ≠ 0) (V.order i) with he|he
  · rw [View.factor,View.δ,he]
    by_cases hi : X.vertex i 0 ≠ 0
    · rw [w.live_time hi]
      exact (h.fast hi).trans hw.1.1
    rw [w.slow_time hi,pow_zero]
    exact h.bounded
  have hh : M * AxisChoice.size (V.order i) w.R ≲ₐ w.S :=
    ((AxisChoice.size_bound _ hw.1.2).mul_left _).trans (h.axial.trans hw.2.1)
  rw [← he] at hh
  exact hh.cancel (mul_ne_zero_iff.mp (he.trans_ne w.spos.ne')).2

lemma Passive.zero (h : S.Passive V i) (hw : S.Fits w) : V.δ w i = 0 :=
  grain_index (k := 0) (by rw [pow_zero]; exact h.units.factor hw) |> Nat.eq_zero_of_le_zero

lemma Role.factor (h : S.Role V d) (hb : S.Basic) (hw : S.Fits w) :
    Lens.timeScale (V := V) d S ≍ₐ V.factor w d.1 := by
  refine ⟨(h.units hb).factor hw,?_⟩
  rcases d with ⟨i,_|_⟩
  · have hh : S.Lateral V i := h
    change V.factor w i ≲ₐ S.y/S.x^(V.height i)
    have hu := (hw.unit V i).axial
    rw [size,hh.1,AxisChoice.size_some] at hu
    apply Dominated.cancel _ (pow_ne_zero (V.height i) hb.xp.ne')
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hb.xp.ne')]
  exact (hw.unit V i).fast (show S.Radial V i from h).1

lemma Report.factor (h : S.Report P) (hv : P.Valid) (hd : d ∈ P.roles) (hw : S.Fits w) :
    C.unit d S ≍ₐ V.factor w d.1 :=
  (C.unit_size (hv.speed hd) _).trans ((h.role _ hd).factor h.toBasic hw)
end Spot
end FastSector

end STLC3
