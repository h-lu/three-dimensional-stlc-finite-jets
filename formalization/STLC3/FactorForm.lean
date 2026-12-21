/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {E H G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} {K : Base l} {z : ι → α → ℝ}
    {u : α → E} {v : α → H} {a b : ℝ} {f g : α → ℝ}

namespace Preparation

/-- A parameter dependent scalar times an analytic unit of limit one.
The zero function is allowed, by setting the scalar equal to zero. -/
def Factored (K : Base l) (z : ι → α → ℝ) (f : α → ℝ) :=
  ∃ m u : α → ℝ, K.known m ∧ FiniteForm K z u ∧ Tendsto u l (𝓝 1) ∧
    ∀ᶠ x in l, f x = m x*u x

namespace Factored
lemma congr (h : Factored K z f) (he : f =ᶠ[l] g) : Factored K z g := by
  obtain ⟨m,u,hm,hu,ht,hf⟩ := h
  exact ⟨m,u,hm,hu,ht,he.symm.trans hf⟩

lemma known (hz : ∀ i, Tendsto (z i) l (𝓝 0)) (hf : K.known f) : Factored K z f :=
  ⟨_,_,hf,FiniteForm.const K hz 1,tendsto_const_nhds,Eventually.of_forall fun _ => (mul_one _).symm⟩

lemma from_unit (h : FiniteForm K z f) (ht : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    Factored K z f := by
  have hu := ht.mul_const a⁻¹
  rw [mul_inv_cancel₀ ha] at hu
  refine ⟨_,_,K.const a,h.mul (FiniteForm.const K h.1 a⁻¹),hu,?_⟩
  exact Eventually.of_forall fun _ => by rw [mul_left_comm,mul_inv_cancel₀ ha,mul_one]

lemma mul (hf : Factored K z f) (hg : Factored K z g) :
    Factored K z (fun x => f x*g x) := by
  obtain ⟨_,_,hm,hu,ht,he⟩ := hf
  obtain ⟨_,_,hn,hv,hr,hh⟩ := hg
  refine ⟨_,_,K.mul hm hn,hu.mul hv,by simpa only [mul_one] using! ht.mul hr,?_⟩
  filter_upwards [he,hh] with x hx hy
  rw [hx,hy,mul_mul_mul_comm]

lemma rpow (h : Factored K z f) (hp : ∀ᶠ x in l, 0 < f x) (r : ℝ)
    (hr : ∀ g : α → ℝ, K.known g → (∀ᶠ x in l, 0 < g x) →
      K.known (fun x => g x ^ r)) : Factored K z (fun x => f x ^ r) := by
  obtain ⟨m,u,hm,hu,ht,hf⟩ := h
  have hh := ht.eventually_const_lt zero_lt_one
  have h₀ : ∀ᶠ x in l, 0 < m x := by
    filter_upwards [hp,hh,hf] with x hp hu he
    exact pos_of_mul_pos_left (hp.trans_eq he) hu.le
  refine ⟨_,_,hr m hm h₀,hu.bind ht (real_power_analytic zero_lt_one r),
    by simpa only [Real.one_rpow] using! ht.rpow_const (p := r) (Or.inl one_ne_zero),?_⟩
  filter_upwards [hf,h₀,hh] with x he hm hu
  rw [he,Real.mul_rpow hm.le hu.le]

lemma bounded (h : Factored K z f) (ht : Tendsto f l (𝓝 a)) : FiniteForm K z f := by
  obtain ⟨m,u,hm,hu,hh,he⟩ := h
  have hn : Tendsto m l (𝓝 a) := by
    have hf := ht.div hh one_ne_zero
    rw [div_one] at hf
    apply hf.congr'
    filter_upwards [he,hh.eventually_ne one_ne_zero] with x hf hx
    rw [Pi.div_apply,hf,mul_div_cancel_right₀ _ hx]
  exact ((FiniteForm.scalar hu.1 hm hn).mul hu).congr (EventuallyEq.symm he)

end Factored

def Controlled (B K : Base l) (z : ι → α → ℝ) :=
  ∀ ⦃f : α → ℝ⦄, B.known f → Factored K z f

variable {B : Base l}

lemma Controlled.small (h : Controlled B K z) : ∀ i, Tendsto (z i) l (𝓝 0) := by
  obtain ⟨_,_,_,h,_,_⟩ := h (B.const 0)
  exact h.1

lemma Controlled.tuple [FiniteDimensional ℝ E] {e : E}
    (h : Controlled B K z) (hu : B.Tuple u) (ht : Tendsto u l (𝓝 e)) :
    FiniteForm K z u := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hf : FiniteForm K z (L ∘ u) := by
    apply FiniteForm.pi h.small
    intro i
    let A := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
    exact (h (hu A)).bounded ((A.continuous.tendsto _).comp ht)
  simpa only [Function.comp_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using!
    hf.bind ((L.continuous.tendsto _).comp ht) (L.symm.analyticAt _)

lemma Controlled.form {w : α → V} (h : Controlled B K z)
    (hw : FiniteForm K z w) (hf : Form B w u) :
    FiniteForm K z u := by
  obtain ⟨hz,P,_,_,_,p,b,F,hp,ht,hF,he⟩ := hf
  exact (((h.tuple hp ht).prod hw).bind (ht.prodMk_nhds hz) hF).congr (EventuallyEq.symm he)

end Preparation
end Tame
end STLC3
