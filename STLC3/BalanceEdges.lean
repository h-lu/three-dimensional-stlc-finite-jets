/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EndpointSigns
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


lemma Turn.lateral_price (w : S.Turn D P i j T M) (ha : P.Quiet)
    (hg : P.G D ≲ₐ R) (ht : T*C.d₀ i D ≲ₐ R) (hm : M*C.l₀ j D ≲ₐ R) :
    D.P C - T*C.d₀ i D ≪ₐ R := by
  have hh := w.close.mass (no_size _) (w.other_mass hg ht hm)
  have hd : T*C.d₀ i S ∼ₐ T*C.d₀ i D := (w.close.coord C (i,true)).mul_left _
  have hp := w.horizontal.radial hh ((w.close.profile P).upper.trans hg) (hd.upper.trans ht)
  rw [ha _ w.horizontal.member,show scalar tiny 0 = 0 from rfl,zero_mul,zero_add] at hp
  exact ((w.close.symm.signed C (no_size _) hh).1.step hp).step (hd.error.trans ht)

lemma Turn.start_balance (w : S.Turn D P i j T M) (ha : P.Quiet) (hp : P.key ≠ 0)
    (ho : HasOrder M (priceOrder M))
    (hg : P.G D ≍ₐ R) (ht : T*C.d₀ i D ≪ₐ R) (hm : M*C.l₀ j D ≲ₐ R)
    (he : Slack (D.entryTerm P j M) (D.radialCost C i T) R) :
    Slack (D.balance P) 0 R := by
  have hq := w.lateral.transverse (w.other_mass hg.1 ht.weak hm) hg.1 hm
  have hy := (w.lateral_price ha hg.1 ht.weak hm).resume ht
  have hs := w.lateral.start_sign ha hp ho hg hm hq
    (he.trans (.le_zero (Faint.unit_mul (D.ay_size _) ht)))
  simpa only [balance,zero_add] using (Slack.le_zero (Faint.unit_mul P.cy hy)).add hs

lemma Turn.stop_balance (w : S.Turn D P i j T M) (ha : P.Quiet)
    (ho : 0 < priceOrder M)
    (hg : P.G D ≲ₐ R) (ht : T*C.d₀ i D ≪ₐ R) (hm : M*C.l₀ j D ≲ₐ R)
    (he : Slack (D.slopeCost C j M) (D.torque P j+D.radialCost C i T) R) :
    Slack 0 (D.balance P) R := by
  have hq := w.lateral.transverse (w.other_mass hg ht.weak hm) hg hm
  have hy := (w.lateral_price ha hg ht.weak hm).resume ht
  have hs := w.lateral.stop_sign ho hq
    (he.adjust (by rw [sub_self]; exact no_cost _) (by
      rw [add_sub_cancel_left]; exact Faint.unit_mul (D.ay_size _) ht))
  simpa only [balance,zero_add] using (Slack.ge_zero (Faint.unit_mul P.cy hy)).add hs

lemma balance_neg (hn : P.a < 0) (hp : S.P C ≪ₐ R)
    (he : Slack 0 (S.balance P) R) : Slack (S.Q C) 0 R := by
  have hu : Slack 0 (P.coefX*S.Q C) R := he.adjust (by rw [sub_self]; exact no_cost _)
    (by rw [balance,add_sub_cancel_right]; exact Faint.unit_mul P.cy hp)
  have ha := Pattern.cx_neg hn
  apply Slack.cancel (a := -P.coefX) _ (neg_pos.mpr ha)
    (Dominated.neg_right.mpr (scalar_lower (show (P.a:ℝ) ≠ 0 by exact_mod_cast hn.ne)))
  rw [mul_zero,neg_mul]
  simpa only [neg_zero] using hu.reverse

end Spot
end FastSector

end STLC3
