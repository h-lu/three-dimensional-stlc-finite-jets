/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UpperOrder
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

lemma floor_power {j : ℝ → ℝ} (hj : one.known j) (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < j s)
    (ht : Tendsto j (𝓝[>] 0) (𝓝 0)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), s^k ≤ j s := by
  obtain ⟨n,hn,u,hu,_,he⟩ := root_analytic hj ht
  obtain ⟨k,hk⟩ := Param.power_floor hu
    (((powers hn).eventually hp).and he |>.mono fun _ hh => hh.1.trans_eq hh.2)
  refine ⟨k+1,Nat.succ_pos _,small_powers hn ?_⟩
  filter_upwards [hk,he,Ioo_mem_nhdsGT one_pos] with s hs he ht
  rw [← pow_mul,he]
  exact (pow_le_pow_of_le_one ht.1.le ht.2.le (le_trans (Nat.le_succ k)
    (Nat.le_mul_of_pos_left _ hn))).trans hs

lemma Range.close (h : A.Range X R C b r) (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r)
    (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (hs : A.slopeCost C*t ≤ 1)
    (he : |u-z| ≤ d) (he' : |v-w| ≤ d) :
    A.value t p q z w ≤ A.value t p q u v + 4*d := by
  have hh := h.change ht hp hq hz hw hu hv
  unfold residue at hh
  have h₁ := mul_le_of_le_one_left (add_nonneg (abs_nonneg (u-z)) (abs_nonneg (v-w))) hs
  linarith only [hh,h₁,he,he',le_abs_self (u-z),neg_le_abs (v-w)]

def Near (f g : ℝ → ℝ) (n : ℕ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), |g r - f r| ≤ r^n

lemma Near.neg {n : ℕ} (h : Near f g n) : Near (fun r => -f r) (fun r => -g r) n :=
  h.mono fun _ hh => by simpa only [neg_sub_neg,abs_sub_comm] using hh

theorem Upper.precision (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) :
    ∃ k : ℕ, 0 < k ∧ ∀ g : ℝ → ℝ, Puiseux g → Near f g k → A.Upper g := by
  obtain ⟨q,d,j,_,_,hj,he⟩ := hu.select ha hf
  obtain ⟨R,C,b,r,h⟩ := ha.range
  have ht : Tendsto j (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (he.mono fun _ h => h.2.2.1.le) (he.mono fun _ h => h.2.2.2.1)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ht' : Tendsto (fun s => j s/4) (𝓝[>] 0) (𝓝 0) := by simpa using ht.div_const 4
  obtain ⟨k,hk,hk'⟩ := floor_power (one.div hj (one.const 4))
    (he.mono fun _ h => div_pos h.2.2.1 (by norm_num)) ht'
  refine ⟨k,hk,?_⟩
  intro g hg hfg
  have hh := ray_local hfg (by simp [hf.zero,hg.zero])
  apply Eventually.frequently
  filter_upwards [he,hk',hh,small_height hf h.radius,small_height hg h.radius,
    Ioo_mem_nhdsGT h.radius,h.small_slope zero_lt_one] with ε he hk he' hu hv hε hs
  obtain ⟨hq,hd,_,_,hj⟩ := he
  refine ⟨q ε,hq,d ε,hd,?_⟩
  have hp := inner_mem hq.1 (show d ε ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  have hp' : (1-d ε)*q ε ∈ Icc 0 ε := ⟨hp.1,hp.2.trans hq.2.le⟩
  have hq' : q ε ∈ Icc 0 ε := ⟨hq.1.le,hq.2.le⟩
  have htime := mul_le_of_le_one_right hε.1.le hd.2
  have h₁ := h.close ⟨mul_nonneg hε.1.le hd.1.le,htime.trans hε.2.le⟩
    ⟨hp'.1,hp'.2.trans hε.2.le⟩ ⟨hq'.1,hq'.2.trans hε.2.le⟩
    (hu _ hp') (hu _ hq') (hv _ hp') (hv _ hq')
    ((mul_le_mul_of_nonneg_left htime h.slope_nonneg).trans hs)
    ((he' _ hp').trans (pow_le_pow_left₀ hp'.1 hp'.2 k))
    ((he' _ hq').trans (pow_le_pow_left₀ hq'.1 hq'.2 k))
  unfold outward at *
  linarith only [hj,h₁,hk]

theorem Lower.precision (hl : A.Lower f) (ha : A.Valid X) (hf : Puiseux f) :
    ∃ k : ℕ, 0 < k ∧ ∀ g : ℝ → ℝ, Puiseux g → Near f g k → A.Lower g := by
  obtain ⟨k,hk,hh⟩ := Upper.precision hl ha.flip hf.neg
  exact ⟨k,hk,fun g hg he => hh _ hg.neg he.neg⟩

end Study
end System
end STLC3
