/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardGrid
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

def pressureBound (a : ℤ) (b h : ℕ) := a.natAbs+h+b*(h+1)

lemma pressure_le {d : ℤ} {b h : ℕ} :
    (d:ℝ)+h+(b:ℝ)*(h+1) ≤ pressureBound d b h := by
  have hu : (d:ℝ) ≤ d.natAbs := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  simp only [pressureBound,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  linarith

namespace Spot
variable {L b' : ℕ} {d : ℤ}

lemma Charged.pressure (h : S.Charged P i false T)
    (ho : HasOrder T (priceOrder T))
    (hp : HasOrder M ((d:ℝ)*S.ordX+b'*S.ordY))
    (hu : pressureBound d b' (V.height i) ≤ L)
    (hx : S.x ≪ₐ C.l₀ i S) (hg : M ≲ₐ T*C.l₀ i S) :
    priceOrder T ≤ L*S.ordX := by
  have ht := h.toBasic.l_order h.valid h.member
  have hr := h.toBasic.x_order.gt ht hx
  have hy : S.ordY ≤ (V.height i+1:ℝ)*S.ordX := by linarith
  have hb := hp.ge (ho.mul ht) hg
  have hf := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg b')
  have ha := pressure_le (d := d) (b := b') (h := V.height i)
  have hh := mul_le_mul_of_nonneg_right (ha.trans (Nat.cast_le.mpr hu)) h.toBasic.xr.1.le
  linarith [h.toBasic.yr.1]

lemma Charged.order_floor (h : S.Charged P i false T)
    (ho : HasOrder T (priceOrder T)) (hi : 0 < V.height i)
    (hl : T*C.l₀ i S ≲ₐ S.y) :
    S.ordX ≤ priceOrder T := by
  have ht := (ho.mul (h.toBasic.l_order h.valid h.member)).ge h.toBasic.y_order hl
  have hu : (1:ℝ) ≤ V.height i := by exact_mod_cast hi
  linarith [le_mul_of_one_le_left h.toBasic.xr.1.le hu]

end Spot
end FastSector

end STLC3
