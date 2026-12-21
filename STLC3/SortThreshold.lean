/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortBalance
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

variable {L : ℕ}

def threshold (L : ℕ) (c : ℝ) := c/(2*((L:ℝ)+L+1))

lemma threshold_pos (L : ℕ) (hc : 0 < r) : 0 < threshold L r := by
  unfold threshold
  positivity

namespace Spot

lemma Charged.cost_lower (h : S.Charged P i false T)
    (hu : 0 < P.G S) (hc : 0 < r) (hh : V.height i ≤ L)
    (hp : P.G S ≲ₐ T*C.l₀ i S → priceOrder T ≤ L*S.ordX)
    (ho : 0 < priceOrder T)
    (hs : ∀ R, P.G S ≲ₐ R → T*C.l₀ i S ≲ₐ R →
        Slack (scalar tiny r*P.G S) (S.slopeCost C i T) R) :
    scalar tiny (threshold L r)*P.G S ≤ T*C.l₀ i S := by
  have hn : 0 < T*C.l₀ i S := mul_pos h.pos h.positive
  by_cases he : T*C.l₀ i S ≲ₐ P.G S
  · have hf := hs _ (same _) he
    have hr : P.G S ≲ₐ T*C.l₀ i S := by
      by_contra ht
      exact hc.not_ge ((hf.trans (Slack.le_zero
        ((slope_size h.toBasic ho _ _).1.faint (smaller ht)))).scalar_sign hu)
    have ha : S.ax T ≤ scalar tiny (L:ℝ) :=
      scalar_le.mpr ((div_le_iff₀ h.toBasic.xr.1).mpr (hp hr))
    have hb : scalar tiny (V.height i:ℝ) ≤ scalar tiny (L:ℝ) :=
      scalar_le.mpr (Nat.cast_le.mpr hh)
    have hv : S.slopeCost C i T ≤ scalar tiny ((L:ℝ)+L+1)*(T*C.l₀ i S) := by
      apply mul_le_mul_of_nonneg_right _ hn.le
      exact (add_le_add hb ha).trans (le_add_of_nonneg_right
        (show 0 ≤ scalar tiny 1 from zero_le_one))
    have hg := ((hf.trans (Slack.of_le hv _)).scale (scalar_factor hc.ne' _).2).twice
      (mul_pos (scalar_pos.mpr hc) hu).le
    have ht : 0 < scalar tiny (2*((L:ℝ)+L+1)) := scalar_pos.mpr (by positivity)
    rw [threshold,show scalar tiny (r/(2*((L:ℝ)+L+1))) =
        scalar tiny r / scalar tiny (2*((L:ℝ)+L+1)) from rfl,
      div_mul_eq_mul_div,div_le_iff₀ ht]
    change _ ≤ _ * (2*scalar tiny ((L:ℝ)+L+1))
    linarith only [hg]
  exact (le_abs_self _).trans ((Faint.unit_mul (scalar_size _ _) (smaller he)).lt hn).le

end Spot
end FastSector

end STLC3
