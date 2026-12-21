/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Margin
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

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

lemma Upper.frequent (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ᶠ q in 𝓝[>] (0:ℝ), 0 < A.margin f ε q := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  filter_upwards [Ioo_mem_nhdsGT h.radius,ha.margin_bounded hf,small_height hf h.radius]
    with ε hε hb hh
  intro hno
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hno.and hb)
  obtain ⟨u,⟨q,hq,d,hd',hg⟩,hs⟩ := (hu.and_eventually
    (Ioo_mem_nhdsGT (lt_min hε.1 hδ))).exists
  have h₁ := hs.2.trans_le (min_le_left ..)
  have h₂ := hs.2.trans_le (min_le_right ..)
  have hq' := hq.2.trans h₁
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hd'.1.le,hd'.2⟩)
  have ht := (mul_le_of_le_one_right hε.1.le hd'.2).trans hε.2.le
  have he := h.mono ⟨mul_nonneg hε.1.le hd'.1.le,ht⟩
    ⟨mul_nonneg hs.1.le hd'.1.le,mul_le_mul_of_nonneg_right h₁.le hd'.1.le⟩
    ⟨hp.1,hp.2.trans (hq'.le.trans hε.2.le)⟩ ⟨hq.1.le,hq'.le.trans hε.2.le⟩
    (hh _ ⟨hp.1,hp.2.trans hq'.le⟩) (hh _ ⟨hq.1.le,hq'.le⟩)
  obtain ⟨hn,hb⟩ := hd ⟨hq.1,hq.2.trans h₂⟩
  exact (hg.trans_le (he.trans (margin_apply hd' hb))).not_ge
    (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hd'.1.le)

def MarginOrder (A : Study) (f : ℝ → ℝ) (k : ℚ) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ q in 𝓝[>] (0:ℝ), BddAbove (A.margins f ε q) ∧
      c*q^(k:ℝ) < A.margin f ε q ∧ A.margin f ε q ≤ K*q^(k:ℝ)

/-- Every upper germ has a nonzero normalized margin for every
sufficiently small fixed budget. Its exponent is independent of the budget. -/
theorem Upper.order (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) :
    ∃ k : ℚ, A.MarginOrder f k := by
  have hh := hu.frequent ha hf
  rcases ramified (ha.margin_known hf) with he|⟨d,j,hj⟩
  · obtain ⟨ε,hz,hp⟩ := ((eventually_curry_iff.mp he).and hh).exists
    obtain ⟨q,hq,hq'⟩ := (hp.and_eventually hz).exists
    exact (hq.ne' hq').elim
  let k : ℚ := (j:ℚ)/d
  refine ⟨k,?_⟩
  filter_upwards [hj.laurent,ha.margin_bounded hf] with ε he hb
  obtain ⟨a,ha',ht⟩ := he.scaled
  have ht' : Tendsto (fun p => A.margin f ε p / p^(k:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa [k] using ht
  have hp : 0 < a := by
    refine lt_of_le_of_ne (ge_of_tendsto ht' ?_) (Ne.symm ha')
    filter_upwards [hb,self_mem_nhdsWithin] with p hb hp
    exact div_nonneg (le_csSup hb (A.margins_zero f ε p)) (Real.rpow_pos_of_pos hp _).le
  refine ⟨a/2,2*a,half_pos hp,by positivity,?_⟩
  filter_upwards [hb,ht'.eventually_const_lt (half_lt_self hp),
    ht'.eventually_le_const (by linarith : a < 2*a),self_mem_nhdsWithin] with p hb hl hu hp
  have hpos := Real.rpow_pos_of_pos hp (k:ℝ)
  exact ⟨hb,(lt_div_iff₀ hpos).mp hl,(div_le_iff₀ hpos).mp hu⟩

theorem Upper.all_radii (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝[>] (0:ℝ), ∃ d ∈ Ioc (0:ℝ) 1,
      0 < A.outward f ε q d := by
  obtain ⟨k,h⟩ := hu.order ha hf
  filter_upwards [h] with ε he
  obtain ⟨c,_,hc,_,he⟩ := he
  filter_upwards [he,self_mem_nhdsWithin] with q hq hp
  obtain ⟨d,hd,hh⟩ := margin_test hq.2.1 (mul_pos hc (Real.rpow_pos_of_pos hp _)).le
  exact ⟨d,hd,(mul_pos (mul_pos hc (Real.rpow_pos_of_pos hp _)) hd.1).trans hh⟩

end Study
end System
end STLC3
