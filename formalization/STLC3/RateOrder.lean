/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateBound
import Mathlib.Tactic.Linarith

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

open Tame.Radius
variable {ε η : ℝ} {k : ℚ}

/-- The leading exponent is fixed before the budget ε. -/
def HasRate (A : Study) (f : ℝ → ℝ) (k : ℚ) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ p in 𝓝[>] (0:ℝ), BddAbove (A.rates f ε p) ∧
      c*p^(k:ℝ) ≤ A.rate f ε p ∧ A.rate f ε p ≤ K*p^(k:ℝ)

def Barrier (A : Study) (f : ℝ → ℝ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Ico 0 η, ∀ q ∈ Ico 0 η, ∀ t ∈ Ico 0 η,
    A.gainAt f t p q ≤ 0

lemma rate_apply (ht : t ∈ Ioc 0 ε) (h₁ : p ≤ 2*q) (h₂ : q ≤ 2*p)
    (hb : BddAbove (A.rates f ε p)) :
    A.gainAt f t p q ≤ A.rate f ε p*t :=
  (div_le_iff₀ ht.1).mp (le_csSup hb
    (.inr ⟨(t,q),ht,h₁,h₂,div_mul_cancel₀ _ ht.1.ne'⟩))

lemma rate_test (ht : d < A.rate f ε p) (hd : 0 ≤ d) :
    ∃ q t, t ∈ Ioc 0 ε ∧ p ≤ 2*q ∧ q ≤ 2*p ∧ d*t < A.gainAt f t p q := by
  obtain ⟨j,hj,hh⟩ := exists_lt_of_lt_csSup ⟨_,A.rates_zero f ε p⟩ ht
  rcases hj with rfl|⟨⟨t,q⟩,ht,hq,hp,he⟩
  · exact (hh.not_ge hd).elim
  exact ⟨q,t,ht,hq,hp,(mul_lt_mul_of_pos_right hh ht.1).trans_eq he⟩

lemma barrier_of_zero (hs : A.Slow f f ε) (he : 0 < ε)
    (hb : ∀ᶠ p in 𝓝[>] (0:ℝ), BddAbove (A.rates f ε p)) (hz : Vanishes (A.rate f ε)) :
    A.Barrier f := by
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hb.and hz)
  let η := min d (ε/3)
  have hη : 0 < η := lt_min hd (by positivity)
  have h₁ : η ≤ ε/3 := min_le_right _ _
  have h₂ : η ≤ ε := by linarith
  refine ⟨η,hη,?_⟩
  intro p hp q hq t ht
  by_contra! hg
  obtain ⟨ht',hp',_,_,h₃,h₄⟩ := hs f (Between.left ..) p ⟨hp.1,hp.2.trans_le h₂⟩
    q ⟨hq.1,hq.2.trans_le h₂⟩ t ⟨ht.1,ht.2.trans_le h₁⟩ hg
  obtain ⟨ha,hb⟩ := hh ⟨hp',hp.2.trans_le (min_le_left _ _)⟩
  have hv := rate_apply ⟨ht',ht.2.le.trans h₂⟩ h₃ h₄ ha
  rw [hb,zero_mul] at hv
  exact hg.not_ge hv

theorem Neutral.dichotomy (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) :
    A.Barrier f ∨ ∃ k : ℚ, A.HasRate f k := by
  obtain ⟨η,K,hη,_,hh⟩ := hn.bounded ha hf ho hX hfail
  rcases ha.rate_order hf with hz|⟨n,j,hj⟩
  · obtain ⟨ε,he,hz,hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hη)).and
      (hz.and (hn.slow ha hf ho hX hfail))).exists
    exact .inl (barrier_of_zero hs he.1
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hη)).mono fun p hp => ⟨K,hh ε he p hp⟩) hz)
  right
  let k : ℚ := (j:ℚ)/n
  refine ⟨k,?_⟩
  filter_upwards [hj,Ioo_mem_nhdsGT hη] with ε he hε
  obtain ⟨a,ha',ht⟩ := he.scaled
  have ht' : Tendsto (fun p => A.rate f ε p / p^(k:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa [k] using ht
  have hp : 0 < a := by
    refine lt_of_le_of_ne (ge_of_tendsto ht' ?_) (Ne.symm ha')
    filter_upwards [Ioo_mem_nhdsGT hη] with p hp
    exact div_nonneg (le_csSup ⟨K,hh ε hε p hp⟩ (A.rates_zero f ε p))
      (Real.rpow_pos_of_pos hp.1 _).le
  refine ⟨a/2,2*a,half_pos hp,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hη,ht'.eventually_const_le (half_lt_self hp),
    ht'.eventually_le_const (by linarith : a < 2*a)] with p h₀ hl hu
  have hpos := Real.rpow_pos_of_pos h₀.1 (k:ℝ)
  exact ⟨⟨K,hh ε hε p h₀⟩,(le_div_iff₀ hpos).mp hl,(div_le_iff₀ hpos).mp hu⟩

lemma HasRate.gain (h : A.HasRate f k) {j : ℚ} (hj : k < j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝[>] (0:ℝ), ∃ q t,
      t ∈ Ioc 0 ε ∧ p ≤ 2*q ∧ q ≤ 2*p ∧ p^(j:ℝ)*t < A.gainAt f t p q := by
  filter_upwards [h] with ε he
  obtain ⟨c,_,hc,_,hh⟩ := he
  filter_upwards [hh,power_lt (show (k:ℝ) < j by exact_mod_cast hj) c⁻¹,
    self_mem_nhdsWithin] with p hp h₁ h₀
  exact rate_test (((inv_mul_lt_iff₀ hc).mp h₁).trans_le hp.2.1)
    (Real.rpow_pos_of_pos h₀ _).le

end Study
end System
end STLC3
