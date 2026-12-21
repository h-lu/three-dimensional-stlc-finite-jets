/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnderProducts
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

variable {K c : ℝ}

theorem Charged.later_growth (h : S.Charged P i false T) (hd : D.Charged P j false M)
    (hk : C.Room K c) (hc : 0 ≤ c) (he : scalar tiny K*T < M)
    (hx : Under D.x S.x) (hy : Under S.y D.y) (hh : V.height i ≤ V.height j) :
    Under (scalar tiny c*(T*C.l₀ i S)) (M*C.l₀ j D) := by
  have hu := hk.compare (h.valid.speed h.member) (hd.valid.speed hd.member) h.pos he
  have hp : 0 ≤ scalar tiny c := scalar_le.mpr hc
  have ht := Under.of_le (mul_nonneg hp (div_pos h.pos
    (Lens.speed_pos (h.valid.speed h.member))).le) hu.le
  have hs := hd.toBasic.small.le
  rw [abs_one,abs_of_pos hd.xp] at hs
  have hb := Under.of_le (pow_nonneg hd.xp.le _) (pow_le_pow_of_le_one hd.xp.le hs hh)
  have hr := hy.div (hb.trans (hx.pow _)) (pow_pos hd.xp _)
  have hy' := ht.mul hr
  rw [C.speed_v,C.speed_v] at hy'
  rw [C.l_eq,C.l_eq]
  convert hy' using 1 <;> ring

theorem Charged.height_drop (h : S.Charged P i false T) (hd : D.Charged P j false M)
    (hk : C.Room K 2) (he : scalar tiny K*T < M)
    (hx : Under D.x S.x) (hy : S.y ∼ₐ D.y)
    (hl : T*C.l₀ i S ∼ₐ M*C.l₀ j D) : V.height j < V.height i := by
  by_contra! hh
  have hu := h.later_growth hd hk (by norm_num) he hx (.of_equiv h.yp.le hy) hh
  exact (Under.strict_gap (x := T*C.l₀ i S) hu (mul_pos h.pos h.positive)) hl
end Spot
end FastSector

end STLC3
