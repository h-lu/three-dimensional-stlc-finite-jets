/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortDomination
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


namespace Individual
variable (J : Individual C i)

lemma other_order (h : S.Basic) (hn : J.amount D ≠ 0) :
    HasOrder (J.amount S) (J.degree S) := by
  have hc : J.coeff/C.speed (i,false) ≠ 0 := by
    intro he
    exact hn (by rw [J.factored,he,show scalar tiny 0 = 0 from rfl,zero_mul])
  have hu := (h.x_order.pow J.key.1).mul (h.y_order.pow J.b)
  have hv := (hu.div (h.x_order.pow (V.height i))).congr (scalar_factor hc _)
  rw [J.factored]
  convert hv using 1
  unfold degree a
  push_cast
  ring

lemma same_level (h : S.Basic) (hd : D.Basic) (hx : D.x ≲ₐ S.x)
    (hy : S.y ∼ₐ D.y) (ha : J.a ≤ 0) : J.amount S ≲ₐ J.amount D := by
  by_cases hc : J.coeff/C.speed (i,false) = 0
  · rw [J.factored,hc,show scalar tiny 0 = 0 from rfl,zero_mul]
    exact no_size _
  have hn : J.amount S ≠ 0 := by
    rw [J.factored]
    exact mul_ne_zero (scalar_nonzero hc) (by have := h.xp; have := h.yp; positivity)
  by_contra he
  have hdg := (J.other_order hd hn).gt (J.other_order h hn) (smaller he)
  rw [degree,degree,Spot.ordY_eq hy.size] at hdg
  linarith only [hdg,mul_le_mul_of_nonpos_left (hd.x_order.ge h.x_order hx)
    (Int.cast_nonpos.mpr ha : (J.a:ℝ) ≤ 0)]

lemma smaller (hj : J.Leads S) (h : S.Report P) (hi : (i,false) ∈ P.roles) (hc : P.B i = 0) :
    J.amount S ≪ₐ P.G S := by
  have he := hj.common h hi
  rwa [hc,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at he

end Individual

lemma Spot.Report.y_degree (h : S.Report P) (hi : (i,false) ∈ P.roles) :
    V.height i*S.ordX < S.ordY :=
  h.y_order.gt (h.x_order.pow _) (h.lateral hi).2.1

end FastSector

end STLC3
