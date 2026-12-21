/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticDegree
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


lemma Spot.Holding.euler (h : S.Holding M) (hb : S.Basic) (hn : C.ε < 0)
    (hm : HasOrder M r) :
    S.budget + scalar tiny S.ordY*S.Q C - scalar tiny r*S.z ≪ₐ M := by
  have hx := (hb.xrate.1.mul_right S.px).faint h.row
  have hy : S.dy*S.py-scalar tiny S.ordY*S.Yp ≪ₐ M := by
    have he := hb.yr.2.1.mul_right S.py
    rw [mul_assoc] at he
    exact he.error.trans ((scalar_size _ _).unit_mul h.col)
  have hz := hm.euler hb.z_an (by rw [hb.origin]; rfl) h.level
  change S.dz-scalar tiny r*S.z ≪ₐ M at hz
  have hw := (hb.unit.mul_left S.dz).error
  rw [mul_one] at hw
  have hv := (hw.trans (hb.zrate.1.trans h.level)).step hz
  rw [budget,Q,Lens.sign_neg hn,neg_one_mul,mul_neg]
  convert (hx.add hy).add hv using 1
  ring

namespace Individual
variable (J : Individual C i)

def total : ℝ := J.a + (J.b:ℝ)

lemma total_pos (ha : 0 < J.a) : 0 < J.total := by
  have hp := J.b_pos
  unfold total
  positivity

lemma degree_pos (h : S.Basic) (ha : 0 < J.a) : 0 < J.degree S := by
  have hx := h.xr.1
  have hy := h.yr.1
  have hp := J.b_pos
  unfold degree
  positivity

lemma fraction (h : S.Basic) (ha : 0 < J.a) : 1/J.total ≤ S.ordY/J.degree S := by
  rw [div_le_div_iff₀ (J.total_pos ha) (J.degree_pos h ha),one_mul,total,degree]
  have he := h.y_order.ge h.x_order h.narrow.weak
  nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (J.a:ℝ))]

end Individual
end FastSector

end STLC3
