/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation

lemma HasOrder.nat {x : Value tiny} {t : ℝ} (h : HasOrder x t) (hx : x ≲ₐ 1) :
    ∃ n : ℕ, x ≍ₐ grain^n ∧ t = (n:ℝ) := by
  obtain ⟨m,n,hh,rfl⟩ := h
  have he := hh.2.trans (hx.mul_right _)
  rw [one_mul] at he
  have hn := grain_index he
  refine ⟨m-n,?_,(Nat.cast_sub hn).symm⟩
  have hz := pow_ne_zero n grain_pos.ne'
  rw [show m = m-n+n by omega,pow_add] at hh
  exact ⟨hh.1.cancel hz,hh.2.cancel hz⟩

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Individual
variable (J : Individual C i)

def degree (S : Spot) := (J.a:ℝ)*S.ordX+J.b*S.ordY

lemma order (h : S.Charged P i false T) (hn : J.amount S ≠ 0) :
    HasOrder (J.amount S) (J.degree S) := by
  have hc : J.coeff ≠ 0 := by
    intro he
    exact hn (by rw [amount,raw,he,show scalar tiny 0 = 0 from rfl,zero_mul,mul_zero])
  have hu := (h.x_order.pow J.key.1).mul (h.y_order.pow J.key.2)
  have hv := (h.l_order h.valid h.member).mul (hu.congr (scalar_factor hc _))
  convert hv using 1
  · rfl
  unfold degree a b
  push_cast
  ring

lemma rescale (h : S.Charged P i false T) (hj : J.Leads S) (hu : J.amount S ≲ₐ M)
    (ht : ¬ J.amount S ≪ₐ M) : ∃ n : ℕ, M ≍ₐ grain^n ∧ grain^n ≲ₐ S.y := by
  have hv := (hj.bound h.toReport h.member).trans h.height_bound
  have hn : J.amount S ≠ 0 := by
    intro he
    apply ht
    rw [he]
    exact no_cost _
  obtain ⟨k,hk,_⟩ := (J.order h hn).nat (hv.trans h.thin.weak)
  have hs : M ≲ₐ J.amount S := by
    by_contra he
    exact ht (smaller he)
  exact ⟨k,⟨hs.trans hk.1,hk.2.trans hu⟩,hk.2.trans hv⟩

end Individual
end FastSector

end STLC3
