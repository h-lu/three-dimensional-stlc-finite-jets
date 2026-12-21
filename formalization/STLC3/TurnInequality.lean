/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnDebit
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


def ax (S : Spot) (T : Value tiny) := scalar tiny (priceOrder T/S.ordX)
def ay (S : Spot) (T : Value tiny) := scalar tiny (priceOrder T/S.ordY)

lemma Basic.ax_pos (h : S.Basic) (hp : 0 < priceOrder T) : 0 < S.ax T :=
  scalar_pos.mpr (div_pos hp h.xr.1)

lemma Basic.ay_pos (h : S.Basic) (hp : 0 < priceOrder T) : 0 < S.ay T :=
  scalar_pos.mpr (div_pos hp h.yr.1)

lemma ax_size (S : Spot) (T : Value tiny) : S.ax T ≲ₐ 1 := scalar_size _ _
lemma ay_size (S : Spot) (T : Value tiny) : S.ay T ≲ₐ 1 := scalar_size _ _

lemma Basic.ax_lower (h : S.Basic) (hp : 0 < priceOrder T) : 1 ≲ₐ S.ax T :=
  scalar_unit _ (div_pos hp h.xr.1)
lemma Basic.ay_lower (h : S.Basic) (hp : 0 < priceOrder T) : 1 ≲ₐ S.ay T :=
  scalar_unit _ (div_pos hp h.yr.1)

def contest (S : Spot) (C : Lens V) (i j : Label m) (T M : Value tiny) :=
  C.sign*(S.ax T*(M*C.l₀ j S) - S.ay T*(T*C.d₀ i S))

theorem Basic.reduce (h : S.Basic) {b U : Value tiny} (hb : 0 ≤ b)
    (he : Slack (b+scalar tiny (priceOrder T)*
      (S.dc C*(T*C.d₀ i S)+S.lc C*(M*C.l₀ j S))) (S.dc C*S.lc C*U) R) :
    Slack (S.contest C i j T M) (-U) R := by
  let u := scalar tiny ((S.ordX*S.ordY)⁻¹)
  have hu : 0 < u := scalar_pos.mpr (inv_pos.mpr (mul_pos h.xr.1 h.yr.1))
  have hx : u*scalar tiny (priceOrder T)*scalar tiny S.ordY = S.ax T :=
    congrArg (scalar tiny) (show (S.ordX*S.ordY)⁻¹*priceOrder T*S.ordY =
      priceOrder T/S.ordX by
      have := h.xr.1
      have := h.yr.1
      field_simp)
  have hy : u*scalar tiny (priceOrder T)*scalar tiny S.ordX = S.ay T :=
    congrArg (scalar tiny) (show (S.ordX*S.ordY)⁻¹*priceOrder T*S.ordX =
      priceOrder T/S.ordY by
      have := h.xr.1
      have := h.yr.1
      field_simp)
  have hd : u*(S.dc C*S.lc C) = -1 :=
    congrArg (scalar tiny) (show (S.ordX*S.ordY)⁻¹*((-C.ε*S.ordX)*(C.ε*S.ordY)) = -1 by
      rw [mul_mul_mul_comm (-C.ε),neg_mul,C.ε_sq,neg_one_mul,mul_neg,
        inv_mul_cancel₀ (mul_pos h.xr.1 h.yr.1).ne'])
  have hs := (Slack.of_le (le_add_of_nonneg_left hb) _).trans he
  have hh := (hs.mul hu.le).scale (show u*R ≲ₐ R from (scalar_size _ _).bounded _)
  rw [← mul_assoc u (S.dc C*S.lc C),hd,neg_one_mul] at hh
  rw [contest,← hx,← hy]
  unfold dc lc at hh
  convert hh using 1
  ring

end Spot
end FastSector

end STLC3
