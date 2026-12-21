/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {M : Move} {k : ℕ} {V W : State} {Q : ℝ → State}

namespace HeightGraph
variable {g : ℝ × Changes → ℝ} {d : ℕ} {s K : ℝ}

/-- Uniform Taylor estimate in the last variables. Factorization
retains the first parameter all the way to zero. -/
lemma uniform (h : A.HeightGraph M f d k g) :
    ∃ K, 0 < K ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ L : Changes →L[ℝ] ℝ, ‖L‖ ≤ K ∧
      ∀ᶠ p in 𝓝 0, |g (s,p)-L p| ≤ K*‖p‖^2 := by
  obtain ⟨J,hJ,_,he⟩ := factor_state h.analytic
  obtain ⟨b,S,hS,hb⟩ := hJ.contDiffAt.exists_lipschitzOnWith
  let K := (b:ℝ)+‖J 0‖+1
  have hb' : (b:ℝ) ≤ K := by unfold K; linarith [norm_nonneg (J 0)]
  have h₁ : Tendsto (fun s : ℝ => (s,(0:Changes),(0:Changes))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have h₂ := hJ.continuousAt.norm.tendsto.eventually_le_const
    (show ‖J 0‖ < K by unfold K; linarith [b.coe_nonneg])
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [h₁.eventually h₂,h₁.eventually ((eventually_mem_set.mpr hS).and he).eventually_nhds,h.zero]
    with s hs hu hz
  refine ⟨_,hs,?_⟩
  have hp : Tendsto (fun p : Changes => (s,p,(0:Changes))) (𝓝 0) (𝓝 (s,0,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hp.eventually hu] with p h
  obtain ⟨hS,h⟩ := h
  change g (s,p)-g (s,0) = J (s,p,0) (p-0) at h
  rw [hz,sub_zero,sub_zero] at h
  have hd : ‖(s,p,(0:Changes))-(s,0,0)‖ ≤ ‖p‖ := by simp [Prod.norm_def]
  have hm := hb.norm_sub_le_of_le hS hu.self_of_nhds.1 hd
  rw [h,← sub_apply,← Real.norm_eq_abs,sq,← mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)))
      (norm_nonneg _)

lemma minimum (h : A.HeightGraph M f d k g) (hp : A.ProtectedRay M t f)
    (ht : 0 < t) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ y : ℝ × ℝ in 𝓝 0, 0 ≤ g (s,y,0) := by
  filter_upwards [h.move t ht,(Radius.powers hd).eventually hp,self_mem_nhdsWithin]
    with s hm hp hs
  have h₁ : Tendsto (fun y : ℝ × ℝ => (s^d+s^k*y.1,f (s^d)+s^k*y.2)) (𝓝 0)
      (𝓝 (s^d,f (s^d))) := by
    simpa using (show ContinuousAt
      (fun y : ℝ × ℝ => (s^d+s^k*y.1,f (s^d)+s^k*y.2)) 0 by fun_prop).tendsto
  have h₂ : Tendsto (fun y : ℝ × ℝ => (y,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h₁.eventually hp,h₂.eventually hm] with y hp hm
  have he := hp _ hm
  simp only [Frame.gain,A.plane,A.height,mul_zero,add_zero,sub_self,norm_zero,sub_zero] at he
  exact nonneg_of_mul_nonneg_right (by linarith only [he]) (pow_pos hs k)

lemma vanish {L : Changes →L[ℝ] ℝ}
    (hl : ∀ᶠ p in 𝓝 0, |g (s,p)-L p| ≤ K*‖p‖^2)
    (hm : ∀ᶠ y : ℝ × ℝ in 𝓝 0, 0 ≤ g (s,y,0)) (y : ℝ × ℝ) : L (y,0) = 0 := by
  have h (v : ℝ × ℝ) : 0 ≤ L (v,0) := by
    have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hv := ht.smul_const v
    rw [zero_smul] at hv
    have h₁ := (ht.const_mul (-K)).mul_const (‖(v,(0:ℝ))‖^2)
    rw [mul_zero,zero_mul] at h₁
    apply le_of_tendsto h₁
    filter_upwards [hv.eventually hm,(hv.prodMk_nhds tendsto_const_nhds).eventually hl,
      self_mem_nhdsWithin] with a hm hl ha
    have hx : (a • v,(0:ℝ)) = a • (v,(0:ℝ)) := by simp
    have he := (le_abs_self _).trans hl
    rw [hx,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg (le_of_lt ha)] at he
    rw [hx] at hm
    apply le_of_mul_le_mul_left _ (show 0 < a from ha)
    linarith only [he,hm]
  have h' := h (-y)
  rw [show (-y,(0:ℝ)) = -(y,(0:ℝ)) by simp,map_neg] at h'
  exact le_antisymm (neg_nonneg.mp h') (h y)


lemma estimate (h : A.HeightGraph M f d k g) (hp : A.ProtectedRay M t f)
    (ht : 0 < t) (hd : 0 < d) :
    ∃ K, 0 < K ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ a, |a| ≤ K ∧
      ∀ᶠ p in 𝓝 (0:Changes), |g (s,p)-a*p.2| ≤ K*‖p‖^2 := by
  obtain ⟨K,hK,he⟩ := h.uniform
  refine ⟨K,hK,?_⟩
  filter_upwards [he,h.minimum hp ht hd] with s he hm
  obtain ⟨L,hL,hl⟩ := he
  refine ⟨L (0,1),?_,?_⟩
  · simpa [Prod.norm_def] using (L.le_opNorm (0,1)).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  filter_upwards [hl] with p hh
  have he : L p = L (0,1)*p.2 := by
    calc
      _ = L ((p.1,0) + p.2 • ((0,1) : Changes)) := by simp
      _ = _ := by rw [map_add,vanish hl hm,map_smul,smul_eq_mul,zero_add,mul_comm]
  rwa [he] at hh

end HeightGraph

end Study
end System
end STLC3
