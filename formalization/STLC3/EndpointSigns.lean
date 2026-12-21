/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EntrySigns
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

variable {N a b : Value tiny} {E : Spot}

namespace Charged
variable (h : S.Charged P j false M)
include h

lemma ax_bound (hp : P.key ≠ 0) (ha : P.Quiet) (ht : HasOrder M (priceOrder M))
    (he : M*C.l₀ j S ≍ₐ P.G S) :
    P.coefX ≤ S.ax M - scalar tiny (V.height j) := by
  apply scalar_le.mpr (show (P.a:ℝ) ≤ priceOrder M/S.ordX - V.height j from ?_)
  rw [le_sub_iff_add_le,le_div_iff₀ h.toBasic.xr.1,h.toBasic.orderL h.valid h.member hp ht he]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
    (by exact_mod_cast (show 1 ≤ P.b from ha.degree h.valid hp))) h.toBasic.yr.1.le)

lemma start_sign (ha : P.Quiet) (hp : P.key ≠ 0) (ht : HasOrder M (priceOrder M))
    (hg : P.G S ≍ₐ R) (hm : M*C.l₀ j S ≲ₐ R)
    (hq : S.Q C - (scalar tiny (P.B j)*P.G S + M*C.l₀ j S) ≪ₐ R)
    (he : Slack (S.entryTerm P j M) 0 R) : Slack (P.coefX*S.Q C) 0 R := by
  refine (Slack.of_error (scaled_q hq)).trans (Slack.trans ?_ he)
  by_cases hu : R ≲ₐ M*C.l₀ j S
  · exact Slack.of_le (add_le_add_right
      (mul_le_mul_of_nonneg_right (h.ax_bound hp ha ht ⟨hm.trans hg.2,hg.1.trans hu⟩)
        (mul_pos h.pos h.positive).le) _) _
  apply Slack.of_error
  rw [entryTerm,add_sub_add_left_eq_sub,← sub_mul]
  exact Faint.unit_mul (P.cx.sub ((S.ax_size M).sub (scalar_size _ _))) (smaller hu)

lemma stop_sign (hp : 0 < priceOrder M)
    (hq : S.Q C - (scalar tiny (P.B j)*P.G S + M*C.l₀ j S) ≪ₐ R)
    (he : Slack (S.slopeCost C j M) (S.torque P j) R) :
    Slack 0 (P.coefX*S.Q C) R := by
  refine Slack.trans ?_ (Slack.of_error (scaled_q hq).reverse)
  by_cases hb : P.B j = 0
  · have hz : S.torque P j = 0 := by
      rw [torque,hb,mul_zero,show scalar tiny 0 = 0 from rfl,zero_mul]
    rw [hz] at he ⊢
    have hf := he.small (slope_pos h hp).le (no_cost _) (same _)
    rw [zero_add]
    exact .ge_zero (Faint.unit_mul P.cx ((slope_size h.toBasic hp C j).2.faint hf))
  have ha : 0 ≤ P.coefX + scalar tiny (V.height j) :=
    scalar_le.mpr (show (0:ℝ) ≤ (P.a:ℝ) + V.height j by exact_mod_cast (P.B_order hb).2)
  obtain ⟨e,he,hh⟩ := he
  refine ⟨e,he,?_⟩
  unfold slopeCost at hh
  have hh' := mul_nonneg (add_nonneg ha (h.toBasic.ax_pos hp).le) (mul_pos h.pos h.positive).le
  simp only [Lens.l₀] at hh ⊢
  linarith

end Charged
end Spot
end FastSector

end STLC3
