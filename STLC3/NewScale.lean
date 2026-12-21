/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerWeight

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

def Extreme (l : Filter α) (a : α → ℝ) := Tendsto a l (𝓝 0) ∨ Tendsto a l atTop

lemma Extreme.congr (h : Extreme l a) (he : a =ᶠ[l] b) : Extreme l b :=
  h.imp (fun hh => hh.congr' he) (fun hh => hh.congr' he)

lemma Extreme.inv (h : Extreme l a) (hp : ∀ᶠ x in l, 0 < a x) :
    Extreme l (fun x => (a x)⁻¹) := by
  rcases h with h|h
  · exact Or.inr (tendsto_nhdsWithin_iff.mpr ⟨h,hp⟩ :
      Tendsto a l (𝓝[>] (0:ℝ))).inv_tendsto_nhdsGT_zero
  exact Or.inl h.inv_tendsto_atTop

lemma Extreme.power (h : Extreme l a) {r : ℝ} (hr : 0 < r) :
    Extreme l (fun x => a x ^ r) := by
  rcases h with h|h
  · left
    simpa only [Real.zero_rpow hr.ne'] using h.rpow_const (p := r) (Or.inr hr.le)
  exact Or.inr ((tendsto_rpow_atTop hr).comp h)

lemma Extreme.rpow (h : Extreme l a) (hp : ∀ᶠ x in l, 0 < a x)
    {r : ℝ} (hr : r ≠ 0) : Extreme l (fun x => a x ^ r) := by
  rcases hr.lt_or_gt with h'|h'
  · have ht := h.power (neg_pos.mpr h')
    refine (ht.inv (hp.mono fun _ hx => Real.rpow_pos_of_pos hx _)).congr ?_
    exact hp.mono fun _ hx => by simp only [Real.rpow_neg hx.le,inv_inv]
  exact h.power h'

/-- The scale of t is independent of every scale in the base. -/
def NewScale (K : Base l) (t : α → ℝ) :=
  (∀ᶠ x in l, 0 < t x) ∧ ∀ ⦃a⦄, Weight K t 1 a → Extreme l a

namespace NewScale

lemma extreme (h : NewScale K t) (ha : Weight K t p a) (hp : p ≠ 0) : Extreme l a := by
  have hb : Weight K t 1 (fun x => a x ^ ((p⁻¹:ℚ):ℝ)) := by
    simpa only [mul_inv_cancel₀ hp] using ha.rpow p⁻¹
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  refine ((h.2 hb).rpow hb.pos hn).congr ?_
  filter_upwards [ha.pos] with x hx
  rw [Rat.cast_inv,← Real.rpow_mul hx.le,inv_mul_cancel₀ hn,Real.rpow_one]

lemma ratio (h : NewScale K t) (ha : Weight K t p a) (hb : Weight K t q b) (hp : p ≠ q) :
    Tendsto (fun x => a x / b x) l (𝓝 0) ∨ Tendsto (fun x => b x / a x) l (𝓝 0) := by
  rcases h.extreme (ha.div hb) (sub_ne_zero.mpr hp) with he|he
  · exact Or.inl he
  exact Or.inr (he.inv_tendsto_atTop.congr' (Eventually.of_forall fun x => inv_div _ _))

lemma limit (h : NewScale K t) (ha : Weight K t p a) :
    (∃ r, Tendsto a l (𝓝 r)) ∨ Tendsto a l atTop := by
  by_cases hp : p = 0
  · subst p
    exact K.either ha.known ha.pos
  exact (h.extreme ha hp).imp_left (fun ht => ⟨_,ht⟩)

end NewScale
end Tame
end STLC3
