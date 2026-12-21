/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UpperMarked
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

variable {ε : ℝ}

lemma Range.small_slope (_h : A.Range X R C b r) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A.slopeCost C * ε ≤ c := by
  have hh := (show ContinuousAt (fun ε : ℝ => A.slopeCost C * ε) 0 by fun_prop).tendsto
  exact (hh.eventually_le_const (by simpa using hc)).filter_mono nhdsWithin_le_nhds

lemma Range.raise (h : A.Range X R C b r) (hε : ε ∈ Ioc 0 r)
    (hq : q ∈ Ioo 0 ε) (hd : d ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (h₁ : 0 ≤ u-z) (h₂ : u-z ≤ v-w)
    (h₃ : 2*A.slopeCost C*ε*d*(v-w) ≤ v-w-(u-z)) :
    A.value (ε*d) ((1-d)*q) q z w ≤ A.value (ε*d) ((1-d)*q) q u v := by
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  have ht : ε*d ∈ Icc 0 r := ⟨mul_nonneg hε.1.le hd.1.le,
    (mul_le_of_le_one_right hε.1.le hd.2).trans hε.2⟩
  have hh := h.change ht ⟨hp.1,hp.2.trans (hq.2.le.trans hε.2)⟩ ⟨hq.1.le,hq.2.le.trans hε.2⟩
    hz hw hu hv
  rw [abs_of_nonneg h₁,abs_of_nonneg (h₁.trans h₂)] at hh
  have hc := mul_le_mul_of_nonneg_left h₂ (mul_nonneg h.slope_nonneg ht.1)
  unfold residue at hh
  linarith only [hc,hh,h₃]

theorem Valid.order (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (hfg : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < g s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q ∈ Ioo 0 ε, ∀ d ∈ Ioc (0:ℝ) 1,
      A.outward f ε q d ≤ A.outward g ε q d := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  obtain ⟨a,h₀,he⟩ := (hg.sub hf).relative (hfg.mono fun _ he => sub_pos.mpr he)
  obtain ⟨η,hη,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and hfg)
  filter_upwards [Ioo_mem_nhdsGT h.radius,Ioo_mem_nhdsGT hη,h.small_slope (half_pos h₀),
    small_height hf h.radius,small_height hg h.radius] with ε hε hη hc h₁' h₂' q hq d hd
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  have hp := inner_mem hq.1 hd'
  have hp' : (1-d)*q ∈ Icc 0 ε := ⟨hp.1,hp.2.trans hq.2.le⟩
  have hq' : q ∈ Icc 0 ε := ⟨hq.1.le,hq.2.le⟩
  obtain ⟨hh,hh'⟩ := h₁ ⟨hq.1,hq.2.trans hη.2⟩
  obtain ⟨hu,hv⟩ := hh d hd'
  have hs : 2*A.slopeCost C*ε*d*(g q - f q) ≤ a*d*(g q-f q) := by
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hh'.le)
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) hd.1.le
  have hz := mul_nonneg (mul_nonneg h₀.le hd.1.le) (sub_nonneg.mpr hh'.le)
  exact h.raise ⟨hε.1,hε.2.le⟩ hq hd (h₁' _ hp') (h₁' _ hq') (h₂' _ hp') (h₂' _ hq')
    hu (sub_nonneg.mp (hz.trans hv)) (hs.trans hv)

theorem Upper.mono (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (hfg : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < g s) : A.Upper g := by
  refine (hu.and_eventually (ha.order hf hg hfg)).mono ?_
  rintro ε ⟨⟨q,hq,d,hd,hg⟩,hh⟩
  exact ⟨q,hq,d,hd,hg.trans_le (hh q hq d hd)⟩

theorem Lower.mono (hu : A.Lower f) (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (hgf : ∀ᶠ s in 𝓝[>] (0:ℝ), g s < f s) : A.Lower g :=
  Upper.mono hu ha.flip hf.neg hg.neg (hgf.mono fun _ he => neg_lt_neg he)

theorem Neutral.between (hf' : A.Neutral f) (hg' : A.Neutral g) (ha : A.Valid X)
    (hf : Puiseux f) (hg : Puiseux g) {u : ℝ → ℝ} (hu : Puiseux u)
    (h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < u s)
    (h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), u s < g s) : A.Neutral u :=
  ⟨fun h => hg'.1 (h.mono ha hu hg h₂),fun h => hf'.2 (h.mono ha hu hf h₁)⟩

end Study
end System
end STLC3
