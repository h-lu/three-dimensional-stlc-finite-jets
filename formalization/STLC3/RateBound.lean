/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GainRate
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

variable {ε η : ℝ}

lemma inner_diff (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    (q-p)/q ∈ Icc (0:ℝ) 1 ∧ (1-(q-p)/q)*q = p := by
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hpq) hq.le,(div_le_iff₀ hq).mpr (by linarith)⟩,?_⟩
  field_simp; ring

lemma diff_control (hf : Puiseux f) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Ioo 0 η, ∀ q ∈ Ioo 0 η, ∀ t : ℝ,
    ε*|p-q| ≤ t*max p q → |f p-f q| ≤ t := by
  obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.secants_small he)
  have hu {p q t : ℝ} (hp : p ∈ Ioo 0 η) (hq : q ∈ Ioo 0 η)
      (hle : p ≤ q) (hh : ε*|p-q| ≤ t*max p q) : |f p-f q| ≤ t := by
    obtain ⟨hd,he'⟩ := inner_diff hp.1.le hle hq.1
    have hv := h hq _ hd
    rw [he',abs_sub_comm,← mul_div_assoc] at hv
    rw [max_eq_right hle,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)] at hh
    exact hv.trans ((div_le_iff₀ hq.1).mpr hh)
  refine ⟨η,hη,?_⟩
  intro p hp q hq t ht
  rcases le_total p q with h₁|h₁
  · exact hu hp hq h₁ ht
  rw [abs_sub_comm,max_comm] at ht
  rw [abs_sub_comm]
  exact hu hq hp h₁ ht

/-- All sufficiently short positive gains are bounded by a constant
times their time budget, even with both radii variable. -/
theorem Slow.rate_cap (hs : A.Slow f f ε) (he : 0 < ε) (hf : Puiseux f)
    (ha : A.Valid X) : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
    ∀ p ∈ Ioo 0 η, ∀ q ∈ Ioo 0 η, ∀ t ∈ Ioo 0 η, A.gainAt f t p q ≤ K*t := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  obtain ⟨u,hu,hh⟩ := diff_control hf he
  obtain ⟨δ,hδ,hd⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.radius)).and (small_height hf h.radius)).exists
  let η := min u (min δ (ε/3))
  have hη : 0 < η := lt_min hu (lt_min hδ.1 (by positivity))
  have h₁ : η ≤ u := min_le_left _ _
  have h₂ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η ≤ ε/3 := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ : η ≤ ε := by linarith
  have h₅ := h₂.trans hδ.2.le
  have hc := h.coeff
  refine ⟨η,1+2*‖A.frame.Z‖*C,hη,by positivity,?_⟩
  intro p hp q hq t ht
  by_cases hg : 0 < A.gainAt f t p q
  · obtain ⟨_,_,_,h₆,_⟩ := hs f (Between.left ..) p ⟨hp.1.le,hp.2.trans_le h₄⟩
      q ⟨hq.1.le,hq.2.trans_le h₄⟩ t ⟨ht.1.le,ht.2.trans_le h₃⟩ hg
    have hv := hh p ⟨hp.1,hp.2.trans_le h₁⟩ q ⟨hq.1,hq.2.trans_le h₁⟩ t h₆
    have hw := (h.value_bound ⟨ht.1.le,ht.2.le.trans h₅⟩ ⟨hp.1.le,hp.2.le.trans h₅⟩
      ⟨hq.1.le,hq.2.le.trans h₅⟩ (hd p ⟨hp.1.le,hp.2.le.trans h₂⟩)
      (hd q ⟨hq.1.le,hq.2.le.trans h₂⟩)).2
    unfold gainAt
    linarith only [hw,(abs_le.mp hv).1]
  exact (le_of_not_gt hg).trans (mul_nonneg (by positivity) ht.1.le)

theorem Neutral.bounded (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ ε ∈ Ioo 0 η, ∀ p ∈ Ioo 0 η,
      K ∈ upperBounds (A.rates f ε p) := by
  obtain ⟨ε,he,hs⟩ := (eventually_mem_nhdsWithin.and (hn.slow ha hf ho hX hfail)).exists
  obtain ⟨η,K,hη,hK,hh⟩ := hs.rate_cap he hf ha
  refine ⟨η/2,K,half_pos hη,hK,?_⟩
  rintro u hu p hp j (rfl|⟨⟨t,q⟩,ht,hq,hq',hj⟩)
  · exact hK.le
  dsimp only at ht hq hq' hj
  apply (mul_le_mul_iff_left₀ ht.1).mp
  rw [hj]
  exact hh p ⟨hp.1,hp.2.trans (half_lt_self hη)⟩ q
    ⟨by linarith [hp.1],by linarith [hp.2]⟩ t ⟨ht.1,(ht.2.trans_lt hu.2).trans (half_lt_self hη)⟩

end Study
end System
end STLC3
