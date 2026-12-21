/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Immediate
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

/-- Positive base coefficient times a fixed rational power. -/
def Weight (K : Base l) (t : α → ℝ) (q : ℚ) (m : α → ℝ) :=
  (∀ᶠ x in l, 0 < t x) ∧ ∃ a, K.known a ∧ (∀ᶠ x in l, 0 < a x) ∧
    ∀ᶠ x in l, m x = a x * t x ^ (q:ℝ)

namespace Weight

lemma pos (h : Weight K t q m) : ∀ᶠ x in l, 0 < m x := by
  obtain ⟨ht,_,_,ha,he⟩ := h
  filter_upwards [ht,ha,he] with x hx hy hz
  rw [hz]
  exact mul_pos hy (Real.rpow_pos_of_pos hx _)

lemma base (ht : ∀ᶠ x in l, 0 < t x) (ha : K.known a) (hp : ∀ᶠ x in l, 0 < a x) :
    Weight K t 0 a :=
  ⟨ht,a,ha,hp,Eventually.of_forall fun _ => by simp⟩

lemma self (K : Base l) (ht : ∀ᶠ x in l, 0 < t x) : Weight K t 1 t :=
  ⟨ht,_,K.const 1,Eventually.of_forall fun _ => one_pos,Eventually.of_forall fun _ => by simp⟩

lemma known (h : Weight K t 0 a) : K.known a := by
  obtain ⟨_,b,hb,_,he⟩ := h
  exact K.congr hb (he.mono fun _ hx => by simpa using hx.symm)

lemma congr (h : Weight K t p a) (he : a =ᶠ[l] b) : Weight K t p b := by
  obtain ⟨ht,m,hm,hp,hh⟩ := h
  exact ⟨ht,m,hm,hp,(he.and hh).mono fun _ hx => hx.1.symm.trans hx.2⟩

lemma mul (h : Weight K t p a) (h' : Weight K t q b) :
    Weight K t (p+q) (fun x => a x * b x) := by
  obtain ⟨ht,m,hm,hp,he⟩ := h
  obtain ⟨_,n,hn,hq,hf⟩ := h'
  refine ⟨ht,_,K.mul hm hn,(hp.and hq).mono fun _ hx => mul_pos hx.1 hx.2,?_⟩
  filter_upwards [ht,he,hf] with x hx hy hz
  rw [hy,hz,Rat.cast_add,Real.rpow_add hx]
  ring

lemma rpow (h : Weight K t p a) (q : ℚ) :
    Weight K t (p*q) (fun x => a x ^ (q:ℝ)) := by
  obtain ⟨ht,m,hm,hp,he⟩ := h
  refine ⟨ht,_,K.root_pos hm hp q,hp.mono fun _ hx => Real.rpow_pos_of_pos hx _,?_⟩
  filter_upwards [ht,hp,he] with x hx hy hz
  rw [hz,Rat.cast_mul,Real.rpow_mul hx.le,Real.mul_rpow hy.le (Real.rpow_nonneg hx.le _)]

lemma inv (h : Weight K t p a) : Weight K t (-p) (fun x => (a x)⁻¹) := by
  simpa [Real.rpow_neg_one] using h.rpow (-1)

lemma div (h : Weight K t p a) (h' : Weight K t q b) :
    Weight K t (p-q) (fun x => a x / b x) := by
  simpa only [sub_eq_add_neg,div_eq_mul_inv] using h.mul h'.inv

lemma pow (h : Weight K t p a) (k : ℕ) : Weight K t (p*k) (fun x => a x^k) := by
  simpa using h.rpow k

lemma root (h : Weight K t p a) (k : ℕ) :
    Weight K t (p/(k:ℚ)) (fun x => a x ^ (k:ℝ)⁻¹) := by
  simpa only [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv] using h.rpow (k:ℚ)⁻¹

lemma quotient (h : Weight K t p a) (h' : Weight K t p b) :
    K.known (fun x => a x / b x) :=
  known (by simpa using h.div h')

end Weight
end Tame
end STLC3
