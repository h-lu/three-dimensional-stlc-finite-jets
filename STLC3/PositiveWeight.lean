/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RatioSigns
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

lemma weight_pos (ha : P.Quiet) (hp : P.key ≠ 0) (ho : HasOrder M (priceOrder M))
    (hpos : 0 < priceOrder M) (hg : P.G S ≍ₐ R) (hr : M*S.x ≪ₐ R)
    (hl : M*C.l₀ j S ≍ₐ R)
    (hq : S.Q C - (scalar tiny (P.B j)*P.G S + M*C.l₀ j S) ≪ₐ R)
    (he : S.nonpositive P R) : 0 < P.logCoeff j := by
  have hx := (hr.trans hl.2).remove_left h.pos.ne'
  have hh : 0 < (V.height j:ℝ) := Nat.cast_pos.mpr (h.short_order hx)
  have hb := ha.degree h.valid hp
  rw [Pattern.logCoeff]
  rcases (show 1 ≤ P.b from hb).eq_or_lt with hb|hb
  · have hu := h.toBasic.orderL h.valid h.member hp ho (hl.trans hg.symm)
    rw [← hb,Nat.cast_one,sub_self,zero_mul,add_zero] at hu
    rw [← hb,Nat.cast_one,one_mul]
    exact pos_of_mul_pos_left (hu ▸ hpos : 0 < _*S.ordX) h.toBasic.xr.1.le
  have hm : 0 ≤ (P.a:ℝ)+V.height j := by
    by_contra! hn
    have ha : P.a < 0 := by exact_mod_cast (show (P.a:ℝ) < 0 by linarith)
    have hz : P.B j = 0 := by
      by_contra hne
      exact hn.not_ge (by exact_mod_cast (P.B_order hne).2)
    rw [hz,show scalar tiny 0 = 0 from rfl,zero_mul,zero_add] at hq
    have hu := (Slack.of_error hq.reverse).trans (he ha)
    have hv := hu.small (mul_pos h.pos h.positive).le (no_cost _) (same _)
    exact hv.not_ge (hl.symm.ne (mul_pos h.pos h.positive).ne') hl.2
  have ht : 1 < (P.b:ℝ) := by exact_mod_cast hb
  linarith [mul_lt_mul_of_pos_right ht hh]

end Charged
end Spot
end FastSector

end STLC3
