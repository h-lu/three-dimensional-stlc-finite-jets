/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm

open Polynomial
variable {m n : ℕ} {a b : ℝ}

/-- Pseudo-division step, with a positive multiplier even for a negative
leading coefficient. All coefficients are polynomial expressions. -/
def lower (m n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C (p.coeff m ^ 2) * q - C (p.coeff m * q.coeff n) * (X^(n-m) * p)

lemma lower_degree {p q : ℝ[X]} (hp : p.natDegree = m) (hq : q.natDegree = n)
    (hm : m ≤ n) (hn : 0 < n) : (lower m n p q).natDegree < n := by
  have h₁ : (X^(n-m) * p).natDegree ≤ n := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,hp,Nat.sub_add_cancel hm]
  have h₂ : (lower m n p q).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hq.le)
      ((natDegree_C_mul_le _ _).trans h₁))
  have h₃ : (lower m n p q).coeff n = 0 := by
    rw [lower,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (Nat.sub_le _ _),
      Nat.sub_sub_self hm]
    ring
  apply h₂.lt_of_ne
  intro he
  have hz : lower m n p q = 0 := leadingCoeff_eq_zero.mp (by rw [← coeff_natDegree,he,h₃])
  rw [hz,natDegree_zero] at he
  exact hn.ne he

lemma lower_index {p q : ℝ[X]} (hp : p ≠ 0) (hm : p.natDegree = m) (n : ℕ) :
    index a b p (lower m n p q) = index a b p q := by
  have hn : 0 < p.coeff m ^ 2 := by
    rw [← hm,coeff_natDegree]
    exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp)
  rw [lower,sub_eq_add_neg,← mul_assoc (C _),← neg_mul,index_add,index_scale _ _ _ _ hn]

lemma index_const_left {p : ℝ[X]} (hp : p.natDegree = 0) (q : ℝ[X]) :
    index a b p q = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp]
  simp [index,sumIn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter E} {p q : E → ℝ[X]}

lemma Family.lower (hp : Family p) (hq : Family q) (m n : ℕ) :
    Family (fun x => Sturm.lower m n (p x) (q x)) :=
  ((scalar ((hp.coeff m).fun_pow 2)).mul hq).sub
    ((scalar ((hp.coeff m).fun_mul (hq.coeff n))).mul ((const _).mul hp))

def Smaller (l : Filter E) (a b : ℝ) (d : ℕ) :=
  ∀ p q : E → ℝ[X], Family p → Family q →
    (∀ᶠ x in l, (p x).natDegree + (q x).natDegree < d) →
    Fixed l (fun x => index a b (p x) (q x))

lemma reduce_index {d : ℕ} (ih : Smaller l a b d) (hp : Family p) (hq : Family q)
    (hp' : ∀ᶠ x in l, p x ≠ 0 ∧ (p x).natDegree = m)
    (hq' : ∀ᶠ x in l, q x ≠ 0 ∧ (q x).natDegree = n)
    (hd : ∀ᶠ x in l, (p x).natDegree + (q x).natDegree ≤ d) (hm : m ≤ n) :
    Fixed l (fun x => index a b (p x) (q x)) := by
  by_cases hn : n = 0
  · have hm' : m = 0 := by omega
    exact ⟨0,hp'.mono (fun x hx => index_const_left (hx.2.trans hm') _)⟩
  have hlt : ∀ᶠ x in l, (p x).natDegree + (lower m n (p x) (q x)).natDegree < d := by
    filter_upwards [hp',hq',hd] with x hx hy hd
    have h₁ := lower_degree hx.2 hy.2 hm (Nat.pos_of_ne_zero hn)
    omega
  exact (ih _ _ hp (hp.lower hq m n) hlt).congr
    (hp'.mono (fun x hx => lower_index hx.1 hx.2 n))

/-- The index is constant once finitely many analytic sign tests at
the base have settled. This includes coincident roots. -/
theorem Stable.index_fixed (h : Stable l) (hab : a < b)
    (hp : Family p) (hq : Family q) : Fixed l (fun x => index a b (p x) (q x)) := by
  obtain ⟨m,hm⟩ := hp.deg
  obtain ⟨n,hn⟩ := hq.deg
  suffices ∀ d, Smaller l a b d from
    this (m+n+1) p q hp hq (Eventually.of_forall (fun x => Nat.lt_succ_of_le
      (Nat.add_le_add (hm x) (hn x))))
  intro d
  induction d with
  | zero =>
    intro p q _ _ he
    exact ⟨0,he.mono (fun x hx => False.elim (Nat.not_lt_zero _ hx))⟩
  | succ d ih =>
    intro p q hp hq hd
    have hd' := hd.mono (fun x hx => Nat.le_of_lt_succ hx)
    rcases h.degree hp with hz|⟨i,hi⟩
    · exact ⟨0,hz.mono (fun x hx => by simp [hx])⟩
    rcases h.degree hq with hz|⟨j,hj⟩
    · exact ⟨0,hz.mono (fun x hx => by simp [hx])⟩
    rcases le_total i j with he|he
    · exact reduce_index ih hp hq hi hj hd' he
    have hu := reduce_index ih hq hp hj hi (hd'.mono (fun x hx => by rwa [add_comm])) he
    have h₁ := (h.sign_left (hp.mul hq) b).map₂ (h.sign_right (hp.mul hq) a) (· - ·)
    refine (h₁.map₂ hu (· - ·)).congr (Eventually.of_forall ?_)
    intro x
    dsimp only
    rw [← index_reciprocity hab,add_sub_cancel_right]

end Sturm
end STLC3
