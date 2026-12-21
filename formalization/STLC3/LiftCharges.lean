/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Lifts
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

variable {k : ℚ} {η δ γ D : ℝ} {W : ℝ → ℝ}

lemma Controlled.sides (h : A.Controlled f k η C) (hk : 1 < k) (hc : 0 < C)
    (hp : p ∈ Ico 0 η) (hq : q ∈ Ico 0 η) (ht : t ∈ Ico 0 η) (hs : C*t ≤ 1/2) :
    A.gainAt f t p q ≤ (C*2^(k:ℝ))*t*p^(k:ℝ) ∧
    A.gainAt f t p q ≤ (C*2^(k:ℝ))*t*q^(k:ℝ) := by
  have h₀ : 0 ≤ min p q := le_min hp.1 hq.1
  have hk' : 0 ≤ (k:ℝ) := by exact_mod_cast (zero_lt_one.trans hk).le
  have hm : 0 ≤ (C*2^(k:ℝ))*t := mul_nonneg (by positivity) ht.1
  have hu := h.cost hk hc hp hq ht hs
  exact ⟨hu.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ (min_le_left _ _) hk') hm),
    hu.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ (min_le_right _ _) hk') hm)⟩

lemma Range.vertical_charge (h : A.Range X R C b r)
    (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r) (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (hγ : 0 < γ) (hx : 0 ≤ d) (hy : 0 ≤ a)
    (e₁ : z = u+γ*d) (e₂ : w = v-γ*a) (hs : A.slopeCost C*t ≤ 1/4)
    (hg : A.value t p q u v ≤ γ/4*(d+a)) :
    A.value t p q z w ≤ -(γ/2*(d+a)) := by
  have hi := h.change ht hp hq hz hw hu hv
  rw [show u-z = -(γ*d) by linarith,show v-w = γ*a by linarith,
    abs_neg,abs_of_nonneg (mul_nonneg hγ.le hx),abs_of_nonneg (mul_nonneg hγ.le hy)] at hi
  have he := hi.trans (mul_le_mul_of_nonneg_right hs
    (add_nonneg (mul_nonneg hγ.le hx) (mul_nonneg hγ.le hy)))
  unfold residue at he
  linarith only [he,hg,e₁,e₂]

lemma interval_lifts (h : A.Range X R D b r) (hf : InitialHeight f)
    (hk : 1 < k) (hd : 0 < d) (hη : 0 < η) (hC : 0 < C)
    (hh : ∀ θ ∈ Icc 0 d, A.Controlled (shift f k θ) k η C) : Nonempty A.Lifts := by
  let γ := d/4
  have hγ : 0 < γ := by unfold γ; positivity
  let U := shift f k (3*γ)
  let V := shift f k γ
  let M := shift f k (2*γ)
  let K := C*2^(k:ℝ)
  have hK : 0 < K := by unfold K; positivity
  have hu := hf.shift hk (3*γ)
  have hv := hf.shift hk γ
  have hm := hf.shift hk (2*γ)
  have hu' : A.Controlled U k η C := hh _ (by unfold γ; constructor <;> linarith)
  have hv' : A.Controlled V k η C := hh _ (by unfold γ; constructor <;> linarith)
  have hm' : A.Controlled M k η C := hh _ (by unfold γ; constructor <;> linarith)
  have he (B : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ δ in 𝓝[>] (0:ℝ), B*δ ≤ a := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact (ht.const_mul B).eventually_le_const (by simpa using ha)
  obtain ⟨δ,⟨hδ,hδη⟩,hδr,hu₀,hv₀,hm₀,h₁,h₂,h₃⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hη)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.radius)).and
        ((small_height hu.1 h.radius).and ((small_height hv.1 h.radius).and
          ((small_height hm.1 h.radius).and ((he C (half_pos one_pos)).and
            ((he K (show 0 < γ/4 by positivity)).and
              (he (A.slopeCost D) (show (0:ℝ) < 1/4 by norm_num))))))))).exists
  have hη' {s} (hs : s ∈ Icc 0 δ) : s ∈ Ico 0 η := ⟨hs.1,hs.2.trans_lt hδη⟩
  have hr' {s} (hs : s ∈ Icc 0 δ) : s ∈ Icc 0 r := ⟨hs.1,hs.2.trans hδr.2.le⟩
  have hs {s} (hs : s ∈ Icc 0 δ) : C*s ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hs.2 hC.le).trans h₁
  refine ⟨U,V,fun p => p^(k:ℝ),γ/2,K,δ,hu,hv,.inr ⟨k,hk,rfl⟩,half_pos hγ,hK,hδ,?_⟩
  constructor
  · intro p hp q hq t ht
    have hp' := Real.rpow_nonneg hp.1 (k:ℝ)
    have hq' := Real.rpow_nonneg hq.1 (k:ℝ)
    refine h.vertical_charge (hr' ht) (hr' hp) (hr' hq) (hu₀ p hp) (hv₀ q hq)
      (hm₀ p hp) (hm₀ q hq) hγ hp' hq' ?_ ?_ ?_ ?_
    · unfold U shift; ring
    · unfold V shift; ring
    · exact (mul_le_mul_of_nonneg_left ht.2 h.slope_nonneg).trans h₃
    have hh := (hm'.sides hk hC (hη' hp) (hη' hq) (hη' ht) (hs ht)).1
    refine hh.trans (mul_le_mul ((mul_le_mul_of_nonneg_left ht.2 hK.le).trans h₂)
      (le_add_of_nonneg_right hq') hp' (by positivity))
  · intro p hp q hq t ht
    exact (hu'.sides hk hC (hη' hp) (hη' hq) (hη' ht) (hs ht)).1
  intro p hp q hq t ht
  exact (hv'.sides hk hC (hη' hp) (hη' hq) (hη' ht) (hs ht)).2

theorem RayBound.lifts (h : A.RayBound) (ha : A.Valid X) : Nonempty A.Lifts := by
  rcases h with ⟨_,hi,h⟩ | ⟨_,hi,_,hk,_,_,_,hd,hη,hC,h⟩
  · exact h.lifts hi
  obtain ⟨_,_,_,_,hr⟩ := ha.range
  exact interval_lifts hr hi hk hd hη hC h

end Study
end System
end STLC3
