/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeakStart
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

namespace Pattern

def rateCap (P : Pattern C) := |(P.a:ℝ)-1|+(P.b:ℝ)
def spread (P : Pattern C) := 2*((P.b:ℝ)+P.rateCap)
lemma cap_nn (P : Pattern C) : 0 ≤ P.rateCap := add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

lemma spread_pos (hb : 0 < P.b) : 2 ≤ P.spread := by
  have he : (1:ℝ) ≤ P.b := by exact_mod_cast hb
  unfold spread
  linarith [P.cap_nn]

end Pattern

namespace Spot

lemma Basic.cap (h : S.Basic) (hp : P.key ≠ 0)
    (ho : HasOrder T (priceOrder T)) (he : T*S.x ≍ₐ P.G S) :
    S.ay T ≤ scalar tiny P.rateCap := by
  refine scalar_le.mpr ((div_le_iff₀ h.yr.1).mpr ?_)
  rw [h.orderR hp ho he,Pattern.rateCap,add_mul]
  exact add_le_add_left (mul_le_mul (le_abs_self _) (h.y_order.ge h.x_order h.narrow.weak)
    h.xr.1.le (abs_nonneg _)) _

lemma Reads.weighted (h : S.Reads P R (P.B j)) (he : S.P C-T ≪ₐ R) :
    S.balance P - (P.coefY*T+S.torque P j) ≪ₐ R := by
  rw [balance,torque_eq,add_sub_add_comm]
  exact (he.scaled_sub P.cy).add (h.scaled_sub P.cx)

lemma Steady.turns (h : S.Steady D P R) (hs : S.Reads P R (P.B j))
    (ht : S.P C-T ≪ₐ R) (hm : D.P C-M ≪ₐ R) :
    (P.coefY*M+D.torque P j) - (P.coefY*T+S.torque P j) ≪ₐ R :=
  (((h.carry _ hs).weighted hm).reverse.step h.balance.reverse).step (hs.weighted ht)

lemma torque_loss (hg : P.G S ≲ₐ R) (hd : Under (P.G D) (P.G S))
    (he : Slack (S.torque P j) T R) (ht : 0 ≤ T) :
    Slack (S.torque P j - D.torque P j) T R := by
  unfold torque at *
  rcases le_total 0 (scalar tiny ((P.a:ℝ)*P.B j)) with hh|hh
  · exact (Slack.of_le (sub_le_self _ (mul_nonneg hh hd.1)) _).trans he
  have hu := (hd.2.scale hg).multiply (neg_nonneg.mpr hh)
    (Dominated.neg_left.mpr (scalar_size _ _))
  obtain ⟨e,he,hh⟩ := hu
  exact ⟨e,he,by rw [neg_mul,neg_mul] at hh; linarith⟩

end Spot
end FastSector

end STLC3
