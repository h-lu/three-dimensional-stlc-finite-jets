/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PaidRadius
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


lemma Charged.price_drop (h : S.Charged P i false T) (k : D.Charged P j false M)
    (ht : HasOrder T (priceOrder T)) (hm : HasOrder M (priceOrder M)) (hc : T ≍ₐ M)
    (hy : D.y ≲ₐ S.y)
    (hh : (V.height j:ℝ)*D.ordX < V.height i*S.ordX) :
    M*C.l₀ j D ≪ₐ T*C.l₀ i S := by
  apply (hm.mul (k.toBasic.l_order k.valid k.member)).faint
    (ht.mul (h.toBasic.l_order h.valid h.member))
  linarith [ht.eq hm hc,k.toBasic.y_order.ge h.toBasic.y_order hy]

lemma HPath.unequal {K : ℝ} (J : S.HPath D P N)
    (h : S.VBound P i T N) (k : D.VBound P j M N)
    (hn : C.ε < 0) (hk : C.Room K 2) (he : scalar tiny K*T < M)
    (ht : HasOrder T (priceOrder T)) (hm : HasOrder M (priceOrder M)) (hc : T ≍ₐ M)
    (hx : S.x ≲ₐ D.x)
    (hg : P.G S ≪ₐ T*C.l₀ i S) (hr : N*S.x ≲ₐ T*C.l₀ i S)
    (hg' : P.G D ≪ₐ T*C.l₀ i S) : False := by
  have hu := J.drop h k hn hk he hg hr hg'
  have hw := J.amount h k hg hr hg' (((J.falling hn).weak.mul_left _).trans hr)
  have hl := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hu : (V.height j:ℝ) < V.height i)
    h.toBasic.xr.1
  rw [h.toBasic.x_order.eq k.toBasic.x_order ⟨hx,(J.falling hn).weak⟩] at hl
  have hz := h.price_drop k.toCharged ht hm hc J.level.lower
    (by rwa [h.toBasic.x_order.eq k.toBasic.x_order ⟨hx,(J.falling hn).weak⟩])
  exact hz.not_ge (mul_pos h.pos h.positive).ne' hw.upper

end Spot
end FastSector

end STLC3
