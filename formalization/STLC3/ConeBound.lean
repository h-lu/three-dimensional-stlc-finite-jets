/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Barrier
public import STLC3.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {A E H : Type*} [NormedAddCommGroup A] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] {L : H →L[ℝ] ℝ} {a : A → E} {f g : A → H}

/-- Near zero the image is separated, up to an error proportional to a. -/
def ConeBound (L : H →L[ℝ] ℝ) (a : A → E) (f : A → H) : Prop :=
  ∃ γ K : ℝ, 0 < γ ∧ 0 ≤ K ∧ ∀ᶠ x in 𝓝 0, γ * ‖f x‖ ≤ L (f x) + K * ‖a x‖

namespace ConeBound

lemma congr (h : ConeBound L a f) (he : f =ᶠ[𝓝 0] g) : ConeBound L a g := by
  obtain ⟨γ,K,hγ,hK,hh⟩ := h
  exact ⟨γ,K,hγ,hK,(hh.and he).mono fun x hx => by rw [← hx.2]; exact hx.1⟩

lemma zero (he : ∀ᶠ x in 𝓝 0, f x = 0) : ConeBound L a f := by
  refine ⟨1,0,one_pos,le_rfl,?_⟩
  filter_upwards [he] with x hx
  simp [hx]

lemma small {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ x in 𝓝 0, ‖f x‖ ≤ C * ‖a x‖) :
    ConeBound L a f := by
  refine ⟨1,(1 + ‖L‖)*C,one_pos,by positivity,?_⟩
  filter_upwards [h] with x hx
  have hl : -L (f x) ≤ ‖L‖ * ‖f x‖ := (neg_le_abs _).trans (L.le_opNorm _)
  linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg L)]

lemma strict {k : ℕ} {u : ℝ → H} {v : H} (h : Leading k u v)
    (hp : 0 < L v) (hn : 0 < L ((-1:ℝ)^k • v)) (b : ℝ → E) : ConeBound L b u := by
  have he : Even k := by
    rcases Nat.even_or_odd k with hk|hk
    · exact hk
    · simp [hk.neg_one_pow] at hn
      linarith
  obtain ⟨g,hg,rfl,hh⟩ := h
  let γ := L (g 0) / (‖g 0‖ + 1)
  have hγ : 0 < γ := div_pos hp (by positivity)
  have hlt : γ * ‖g 0‖ < L (g 0) := by
    have h₁ : γ * (‖g 0‖ + 1) = L (g 0) := div_mul_cancel₀ _ (by positivity)
    linarith
  have hc : ∀ᶠ x in 𝓝 0, γ * ‖g x‖ < L (g x) :=
    (continuousAt_const.mul hg.continuousAt.norm).eventually_lt
      (L.continuous.continuousAt.comp hg.continuousAt) hlt
  refine ⟨γ,0,hγ,le_rfl,?_⟩
  filter_upwards [hh,hc] with x hx hcx
  rw [hx, map_smul, smul_eq_mul, zero_mul, add_zero, norm_smul,
    Real.norm_of_nonneg (he.pow_nonneg _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hcx.le (he.pow_nonneg _)

lemma finite {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → A → H}
    (h : ∀ i, ConeBound L a (F i)) :
    ∃ γ K : ℝ, 0 < γ ∧ 0 ≤ K ∧ ∀ᶠ x in 𝓝 0, ∀ i, γ * ‖F i x‖ ≤ L (F i x) + K * ‖a x‖ := by
  choose γ K hγ hK he using h
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ γ Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ K Finset.univ_nonempty
  refine ⟨γ i,K j,hγ i,hK j,eventually_all.mpr ?_⟩
  intro l
  filter_upwards [he l] with x hx
  exact (mul_le_mul_of_nonneg_right (hi l (Finset.mem_univ _)) (norm_nonneg _)).trans
    (hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hj l (Finset.mem_univ _))
      (norm_nonneg _))))

lemma off_curve [CompleteSpace H] {V : State → H} {G : ℝ → State} {P : Axis}
    {W : State → H} {b : ℝ → ℝ} (hv : AnalyticAt ℝ V 0)
    (hg : Tendsto G (𝓝 0) (𝓝 0)) (h : ConeBound L b (V ∘ G))
    (hp : ∀ q, ‖q - G (P q)‖ ≤ ‖W q‖) (hb : ∀ q, ‖b (P q)‖ ≤ ‖W q‖) :
    ConeBound L W V := by
  obtain ⟨γ,K,hγ,hK,he⟩ := h
  obtain ⟨k,U,hU,hl⟩ := hv.contDiffAt.exists_lipschitzOnWith
  have ht := P.continuous.tendsto 0
  rw [map_zero] at ht
  refine ⟨γ,K + (γ + ‖L‖)*k,hγ,by positivity,?_⟩
  filter_upwards [ht.eventually he,hU,(hg.comp ht).eventually hU] with q hq hq' hq''
  have hd := hl.norm_sub_le_of_le hq' hq'' (hp q)
  have h₁ := (norm_sub_norm_le _ _).trans hd
  have h₂ : L (V (G (P q))) - L (V q) ≤ ‖L‖ * (k * ‖W q‖) := by
    rw [← map_sub]
    refine (le_abs_self _).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rwa [norm_sub_rev]
  simp only [Function.comp_apply] at hq h₁
  linarith [mul_le_mul_of_nonneg_left h₁ hγ.le,mul_le_mul_of_nonneg_left (hb q) hK]

end ConeBound


theorem System.STLC.coneBound [CompleteSpace H] {m : ℕ} {X : System m}
    (hst : X.STLC) {W : State → H} (hw : AnalyticAt ℝ W 0) (hw₀ : W 0 = 0)
    (hd : ∀ i, ConeBound L W (fun q => fderiv ℝ W q (X.vertex i q))) :
    ∀ᶠ q in 𝓝 (0:State), L (W q) ≤ 0 → W q = 0 := by
  obtain ⟨γ,K,hγ,hK,he⟩ := ConeBound.finite hd
  have hd' : ∀ᶠ q in 𝓝 (0:State), ∀ i, ‖fderiv ℝ W q (X.vertex i q)‖ ≤
      (γ⁻¹ • L) (fderiv ℝ W q (X.vertex i q)) + γ⁻¹*K * ‖W q‖ := by
    filter_upwards [he] with q hq i
    rw [smul_apply, smul_eq_mul,mul_assoc,← mul_add, le_inv_mul_iff₀ hγ]
    exact hq i
  filter_upwards [hst.barrier hw hw₀ (mul_nonneg (inv_pos.mpr hγ).le hK) hd'] with q hq hq'
  apply hq
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hγ).le hq'

end STLC3
