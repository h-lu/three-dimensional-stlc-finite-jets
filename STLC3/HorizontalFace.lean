/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpatialExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open Taylor Polynomial
variable {w : PlaneWeight} {δ L k l : ℕ} {f : ℝ × ℝ → ℝ} {p q : ℝ[X]} {a b c : ℝ}
open MonotoneChart
variable {t K : ℕ} {v : Space} {A : Space → ℝ} {U : ℝ × Space → ℝ}

lemma Face.constant (h : w.Face δ K f p) (hd : 0 < δ) (hk : K ≤ w.y) :
    p = Polynomial.C (p.coeff 0) := by
  ext l
  by_cases hl : l = 0
  · simp [hl]
  rw [coeff_C,ite_eq_right hl]
  by_contra hn
  obtain ⟨k,he⟩ := h.used l hn
  have := Nat.le_mul_of_pos_right w.y (Nat.pos_of_ne_zero hl)
  unfold level at he
  omega

lemma Face.first (h : w.Face δ w.x f p) (hd : 0 < δ) (hn : p.coeff 0 ≠ 0) :
    δ = w.x ∧ p.coeff 0 = f 0 := by
  obtain ⟨k,hk⟩ := h.used 0 hn
  have hz : k = 0 := by
    by_contra he
    have := Nat.le_mul_of_pos_right w.x (Nat.pos_of_ne_zero he)
    unfold level at hk; omega
  subst k
  exact ⟨by simpa [level] using hk,h.read 0 0 hk⟩

lemma Face.axis_value (h : w.Face δ K f p) (he : δ + w.x*k = K)
    (hl : Leading k (fun x => f (x,0)) c) : p.coeff 0 = c :=
  (h.read k 0 (by simpa [level] using he)).trans (cell_axis hl)

lemma Part.horizontal (h : w.Part t L δ K A p U) (hd : 0 < δ) (hk : K ≤ w.y)
    (hv : Ground t v) (hx : 0 < v.1) :
    U (0,v) = v.1^(w.ratio K - w.ratio δ) * p.coeff 0 := by
  rw [h.value _ hv hx (.inl hd),limitValue]
  conv_lhs => rw [h.face.constant hd hk,eval_C]

lemma Part.vertical (h : w.Part t L δ L A p U) (hd : 0 < δ ∨ v.2.2 = 0)
    (hv : Ground t v) (hx : 0 < v.1) :
    U (0,v) = v.1^(w.ratio L - w.ratio δ) * p.eval (v.2.1 / v.1^w.ratio w.y) :=
  h.value _ hv hx hd

end FastSector.PlaneWeight

end STLC3
