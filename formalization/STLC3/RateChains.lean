/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Accumulate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

variable {ε η : ℝ} {j k : ℚ}

lemma ray_at (A : Study) (f : ℝ → ℝ) (hp : 0 ≤ p) :
    A.frame.ray A.dir f p = A.atRay p (f p) := by rw [Frame.ray,abs_of_nonneg hp,atRay]

lemma band_repeat (h : A.Range X R C b r) (hs : A.Slow f f η)
    (hj : 0 < j) (hε : 0 < ε) (h₁ : 16*ε ≤ η) (h₂ : 8*ε ≤ r)
    (hf : ∀ z ∈ Icc 0 (8*ε), |f z| ≤ r)
    (hp : p ∈ Ioc 0 ε) (hw : A.bandSteps f j ε p) :
    ∃ a : ℝ, 0 < a ∧ Ray.CanRepeat X A.frame.Z (A.cone R) (A.frame.ray A.dir f)
      f p ε (8*p/η) (A.timeCost C) (p^(j:ℝ)) a := by
  obtain ⟨a,ha,he⟩ := hw
  refine ⟨a,ha,?_⟩
  intro x hx
  have hx' := hp.1.trans_le hx.1
  obtain ⟨t,ht,q,ht',hq,hq',hg⟩ := he x hx
  rw [ite_eq_left hx'] at hg
  have ht₀ := ha.trans_le ht
  have hy : 0 < q := by linarith only [hx',hq]
  have hx₁ : x ≤ 8*ε := by linarith only [hp.2,hx.2,hε]
  have hq₁ : q ≤ 8*ε := by linarith only [hp.2,hx.2,hq']
  have hpos := (mul_pos (Real.rpow_pos_of_pos hx' (j:ℝ)) ht₀).trans hg
  obtain ⟨_,_,_,hd,_⟩ := hs f (Between.left f f) x ⟨hx'.le,by linarith⟩ q ⟨hy.le,by linarith⟩
    t ⟨ht₀.le,by linarith⟩ hpos
  have hp' : 0 < p := hp.1
  have hh := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hp'.le hx.1 (by exact_mod_cast hj.le : (0:ℝ) ≤ j)) ht₀.le
  obtain ⟨T,D,h₃,h₄,h₅⟩ := h.route ⟨ht₀.le,by linarith⟩ ⟨hx'.le,hx₁.trans h₂⟩
    ⟨hy.le,hq₁.trans h₂⟩ (hf x ⟨hx'.le,hx₁⟩) (hf q ⟨hy.le,hq₁⟩)
    (fun h => (hx'.ne' h).elim) (fun h => (hy.ne' h).elim) (by positivity) (hh.trans_lt hg)
  refine ⟨q,t,T,D,⟨ht,ht'⟩,?_,by rw [ray_at A f hx'.le,ray_at A f hy.le]; exact h₃,
    h₄.le,by linarith only [h₅]⟩
  have hmax : max x q ≤ 8*p := max_le (by linarith [hx.2]) (by linarith [hx.2])
  rw [abs_sub_comm,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < η)]
  linarith only [hd,mul_le_mul_of_nonneg_left hmax ht₀.le]

/-- A chain in a fixed annulus, with a variable small external budget
and every radius below a power of that budget. -/
theorem HasRate.chains (hh : A.HasRate f k) (ha : A.Valid X) (hf : Puiseux f)
    (hn : A.Neutral f) (ho : A.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬ X.PowerBall) (hj : 0 < j) (hkj : k < j) :
    ∃ (R C : ℝ) (n : ℕ), 0 < C ∧ 0 < n ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc 0 (ε^n), ∃ x ∈ Icc p (4*p), ∃ T D,
        X.Route A.frame.Z R (A.frame.ray A.dir f (2*p)) (A.frame.ray A.dir f x) T D 0 ∧
          p^(j:ℝ)*ε ≤ D ∧ T+D ≤ C*ε + f x - f (2*p) := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  obtain ⟨η,hη,hs⟩ := (eventually_mem_nhdsWithin.and (hn.slow ha hf ho hX hfail)).exists
  change 0 < η at hη
  obtain ⟨n,hn',hu⟩ := hh.steps ha hf hkj
  obtain ⟨δ,hδ,hv⟩ := (eventually_mem_nhdsWithin.and (small_height hf h.radius)).exists
  change 0 < δ at hδ
  have hc := h.time_pos
  refine ⟨A.cone R,2*A.timeCost C,n,by positivity,hn',?_⟩
  have hr := h.radius
  filter_upwards [hu,Ioo_mem_nhdsGT (by positivity : 0 < η/16),
    Ioo_mem_nhdsGT (by positivity : 0 < δ/8),Ioo_mem_nhdsGT (by positivity : 0 < r/8),
    Ioo_mem_nhdsGT one_pos] with ε he h₁ h₂ h₃ hε p hp
  have hp' : p ≤ ε := hp.2.trans (pow_le_of_le_one hε.1.le hε.2.le hn'.ne')
  have hp₀ := hp.1
  obtain ⟨a,h₀,hrep⟩ := band_repeat h hs hj hε.1 (by linarith [h₁.2]) (by linarith [h₃.2])
    (fun z hz => hv z ⟨hz.1,by linarith [hz.2,h₂.2]⟩) ⟨hp.1,hp'⟩ (he p hp)
  have hsz : (8*p/η)*(2*ε) ≤ p := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hη]
    linarith only [mul_lt_mul_of_pos_left h₁.2 hp₀]
  obtain ⟨x,hx,t,ht,T,D,hroute,hd,he⟩ := Ray.accumulate hrep hp.1 hε.1 h₀ (by positivity) hsz
  exact ⟨x,hx,T,D,hroute,(mul_le_mul_of_nonneg_left ht.1
    (Real.rpow_pos_of_pos hp₀ _).le).trans hd,by linarith only [he,mul_le_mul_of_nonneg_left ht.2 hc.le]⟩

end Study
end System
end STLC3
