/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortPowers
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

namespace Spot.Charged
variable (h : S.Charged P i false T) (hd : D.Charged P j false M)
    {K c : ℝ}
include h hd

lemma weighted_growth (hk : C.Room K c) (hc : 0 ≤ c) (he : scalar tiny K*T < M)
    (hx : Under D.x S.x) (hy : S.y ∼ₐ D.y) (hh : V.height i ≤ V.height j)
    (hn : P.key ≠ 0) (hi : P.B i ≠ 0) :
    Under (scalar tiny c*(T*C.l₀ i S)*P.G D) (M*C.l₀ j D*P.G S) := by
  rcases le_total 0 P.a with ha|ha
  · exact (h.later_growth hd hk hc he hx (.of_equiv h.yp.le hy) hh).mul
      (h.g_left hd.toBasic hn hx hy ha)
  have hu := hk.compare (h.valid.speed h.member) (hd.valid.speed hd.member) h.pos he
  have hp : 0 ≤ scalar tiny c := scalar_le.mpr hc
  have ht := Under.of_le (mul_nonneg hp (div_pos h.pos
    (Lens.speed_pos (h.valid.speed h.member))).le) hu.le
  have hs := hd.toBasic.small.le
  rw [abs_one,abs_of_pos hd.xp] at hs
  have hm : V.cap-P.key.1 ≤ V.height i := by
    have hw := (P.B_order hi).2
    rw [Pattern.a,ite_eq_right hn] at hw
    omega
  have hr := hx.powers hs hm hh
  have hy' := (Under.of_equiv h.yp.le hy).mul ((Under.of_equiv hd.yp.le hy.symm).pow P.b)
  have hw := ht.mul (hy'.div hr (mul_pos (pow_pos hd.xp _) (pow_pos h.xp _)))
  rw [C.speed_v,C.speed_v] at hw
  rw [P.negative_form h.toBasic hn ha,P.negative_form hd.toBasic hn ha,C.l_eq,C.l_eq]
  convert hw using 1 <;> ring

end Spot.Charged
end FastSector

end STLC3
