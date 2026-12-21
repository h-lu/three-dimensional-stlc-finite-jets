/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExitSigns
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

variable {N : Value tiny}

lemma torque_bound (hg : P.G S ≲ₐ R) (j : Label m) : S.torque P j ≲ₐ R :=
  (scalar_size _ _).unit_mul hg

lemma torque_small (hg : P.G S ≪ₐ R) (j : Label m) : S.torque P j ≪ₐ R :=
  Faint.unit_mul (scalar_size _ _) hg

lemma slope_size (h : S.Basic) (hp : 0 < priceOrder T) (C : Lens V) (i : Label m) :
    S.slopeCost C i T ≍ₐ T*C.l₀ i S := by
  have hv : 0 ≤ scalar tiny (V.height i) :=
    scalar_le.mpr (show (0:ℝ) ≤ V.height i by positivity)
  have ha := h.ax_pos hp
  have hu := (h.ax_lower hp).trans (last hv ha.le)
  exact ⟨((scalar_size _ _).add (S.ax_size _)).bounded _,
    by simpa only [one_mul] using! hu.mul_right (T*C.l₀ i S)⟩

lemma radial_size (h : S.Basic) (hp : 0 < priceOrder T) (C : Lens V) (i : Label m) :
    S.radialCost C i T ≍ₐ T*C.d₀ i S :=
  ⟨(S.ay_size T).bounded _,by simpa only [one_mul] using! (h.ay_lower hp).mul_right (T*C.d₀ i S)⟩

lemma slope_pos (h : S.Charged P i false T) (hp : 0 < priceOrder T) :
    0 < S.slopeCost C i T :=
  mul_pos (add_pos_of_nonneg_of_pos (scalar_le.mpr (show (0:ℝ) ≤ V.height i by positivity))
    (h.toBasic.ax_pos hp)) (mul_pos h.pos h.positive)

lemma radial_pos (h : S.Report P) (hv : P.Valid) (hi : (i,true) ∈ P.roles)
    (ht : 0 < T) (hp : 0 < priceOrder T) : 0 < S.radialCost C i T :=
  mul_pos (h.toBasic.ay_pos hp) (mul_pos ht (h.weight hv hi))

lemma exit_upper (h : S.Charged P j false M) (hp : 0 < priceOrder M)
    (hg : P.G S ≲ₐ R) (ht : T*C.d₀ i S ≲ₐ R)
    (he : Slack (S.slopeCost C j M) (S.torque P j+S.radialCost C i T) (M*C.l₀ j S)) :
    M*C.l₀ j S ≲ₐ R := by
  obtain ⟨e,he,hh⟩ := he
  have hv := (slope_size h.toBasic hp C j).2.trans (below (slope_pos h hp).le hh)
  exact (hv.absorb he).trans ((torque_bound hg _).add ((S.ay_size T).unit_mul ht))

lemma exit_lower (h : S.Report P) (hv : P.Valid) (hi : (i,true) ∈ P.roles)
    (ht : 0 < T) (hp : 0 < priceOrder T)
    (hg : P.G S ≲ₐ R) (hm : M*C.l₀ j S ≲ₐ R)
    (he : Slack (S.torque P j+S.radialCost C i T) (S.slopeCost C j M) (T*C.d₀ i S)) :
    T*C.d₀ i S ≲ₐ R := by
  obtain ⟨e,he,hh⟩ := he
  have hu : S.radialCost C i T ≤ S.slopeCost C j M - S.torque P j + e := by linarith
  have hj := (radial_size h.toBasic hp C i).2.trans (below (radial_pos h hv hi ht hp).le hu)
  have hs := ((scalar_size tiny (V.height j)).add (S.ax_size M)).unit_mul hm
  exact (hj.absorb he).trans (hs.sub (torque_bound hg _))
end Spot
end FastSector

end STLC3
