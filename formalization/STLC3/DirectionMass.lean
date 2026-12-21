/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable {M J : Value tiny} {δ : ℝ}

variable [Fintype κ] {q : κ ⊕ Option κ}

namespace Limits
variable (h : B.Limits m A D)
include h

lemma early (x : Place n (Value tiny)) (r : κ) :
    B.firstAt r x ≲ₐ B.lengthAt m A D x := by
  have ha := scalar_pos (U := tiny) |>.mpr (h.coefficients r)
  have ht := (via (B.coord_bound m A D x (.inl r))).mul_bound (scalar_size tiny (A r))
  rwa [h.high,div_mul_cancel₀ _ ha.ne'] at ht

lemma late (x : Place n (Value tiny)) (r : κ) :
    B.priceAt r x ≲ₐ along tiny B.ε * B.lengthAt m A D x := by
  have ht := (via (B.coord_bound m A D x (.inr (some r)))).mul_left (along tiny B.ε)
  rwa [h.low,mul_div_cancel₀ _ (h.root x.slot).1.ne'] at ht

omit h in
lemma fare_bound (x : Place n (Value tiny)) (he : 0 < along tiny B.ε) :
    B.fare D ≲ₐ along tiny B.ε * B.lengthAt m A D x := by
  have ht := (via (B.coord_bound m A D x (.inr none))).mul_left (along tiny B.ε)
  rwa [bottom,mul_div_cancel₀ _ he.ne'] at ht

lemma shift_price (r : κ) (hx : x ∈ Icc (enter i) (enter j)) (hy : y ∈ Icc (enter i) (enter j))
    (hz : ∀ t ∈ Icc (enter i) (enter j), B.lengthAt m A D t ≤ M) :
    B.priceAt r y - B.priceAt r x ≲ₐ B.T*M := by
  have hs (t : Place n (Value tiny)) (ht : t ∈ Icc (enter i) (enter j)) :
      B.lengthAt m A D t ≲ₐ M := Scale.below (h.length_pos t).le (hz t ht)
  have hd := (fare_bound (B := B) (m := m) (D := D) (A := A) x (h.root i).1).trans
    ((h.root i).2.1.weak.unit_mul (hs x hx))
  have hh (a b : Place n (Value tiny)) (ha : a ∈ Icc (enter i) (enter j))
      (hb : b ∈ Icc (enter i) (enter j)) (hab : a ≤ b) :
      B.priceAt r b - B.priceAt r a ≲ₐ B.T*M := by
    have he := Icc_subset_Icc ha.1 hb.2
    exact h.travel _ hab (fun t ht u => (h.late t u).trans
      ((h.root i).2.1.weak.unit_mul (hs t (he ht))))
      (fun t ht u => (h.early t u).trans (hs t (he ht))) hd
  rcases le_total x y with e|e
  · exact hh _ _ hx hy e
  rw [← neg_sub]
  exact Dominated.neg_left.mpr (hh _ _ hy hx e)

lemma low_faint (x : Place n (Value tiny)) (r : Option κ)
    (he : B.coord m A D x (.inr r)*along tiny B.ε ≲ₐ B.T * B.lengthAt m A D x) :
    B.ray m A D x (.inr r) ≪ₐ 1 := by
  obtain ⟨hp,hs,ht⟩ := h.root x.slot
  rw [← ht,mul_right_comm (along tiny B.ε)] at he
  rw [ray_eq]
  exact ((he.cancel hp.ne').div (h.length_pos x).ne').faint hs

end Limits
end Portion
end Transport
end STLC3
