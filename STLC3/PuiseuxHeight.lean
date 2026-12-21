/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Secant
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace RayHeight

variable {n m k : ℕ} {f g u : ℝ → ℝ}

def root (n : ℕ) (t : ℝ) := t^((n:ℝ)⁻¹)

lemma root_zero (hn : 0 < n) : root n 0 = 0 := Real.zero_rpow (by positivity)

lemma root_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < root n t :=
  Real.rpow_pos_of_pos ht _

lemma root_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ root n t :=
  Real.rpow_nonneg ht _

lemma root_pow (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) : (root n t)^n = t :=
  Real.rpow_inv_natCast_pow ht hn.ne'

lemma pow_root (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) : root n (t^n) = t :=
  Real.pow_rpow_inv_natCast ht hn.ne'

lemma root_near (hn : 0 < n) : Tendsto (root n) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have h : ContinuousAt (root n) 0 :=
    Real.continuousAt_rpow_const _ _ (.inr (by positivity))
  have ht := h.tendsto
  rw [root_zero hn] at ht
  exact tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ hh => root_pos _ hh⟩

lemma small_powers {P : ℝ → Prop} (hn : 0 < n)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), P (t^n)) : ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
  filter_upwards [(root_near hn).eventually h,self_mem_nhdsWithin] with r hr hr'
  rwa [root_pow hn (show 0 < r from hr').le] at hr

/-- A real Puiseux germ with zero constant term. Only its values for
nonnegative radius are prescribed. -/
structure Expansion (f : ℝ → ℝ) (n : ℕ) (u : ℝ → ℝ) : Prop where
  pos : 0 < n
  analytic : AnalyticAt ℝ u 0
  origin : f 0 = 0
  zero : u 0 = 0
  eq : ∀ᶠ t in 𝓝[>] (0:ℝ), f (t^n) = u t

def Puiseux (f : ℝ → ℝ) := ∃ n u, Expansion f n u

namespace Expansion
variable {v : ℝ → ℝ} (h : Expansion f n u)
include h

lemma closed : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 s, f (t^n) = u t := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.eq
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs t ht
  rcases ht.1.eq_or_lt with ht'|ht'
  · rw [← ht',zero_pow h.pos.ne',h.origin,h.zero]
  exact hd ⟨ht',ht.2.trans_lt hs.2⟩

lemma refine_by (hm : 0 < m) : Expansion f (n*m) (fun t => u (t^m)) := by
  refine ⟨Nat.mul_pos h.pos hm,h.analytic.comp_of_eq (analyticAt_id.fun_pow m)
    (zero_pow hm.ne'),h.origin,by simp [hm.ne',h.zero],?_⟩
  filter_upwards [(Param.pow_near hm).eventually h.eq] with t ht
  rwa [Nat.mul_comm,pow_mul]

lemma repr : ∀ᶠ r in 𝓝[>] (0:ℝ), f r = u (root n r) := by
  filter_upwards [(root_near h.pos).eventually h.eq,self_mem_nhdsWithin] with r hr hr'
  rwa [root_pow h.pos (show 0 < r from hr').le] at hr

lemma limit : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := h.analytic.continuousAt.tendsto
  rw [h.zero] at ht
  exact (ht.comp ((root_near h.pos).mono_right nhdsWithin_le_nhds)).congr'
    (h.repr.mono fun _ hr => hr.symm)

lemma neg : Expansion (fun x => -f x) n (fun t => -u t) :=
  ⟨h.pos,h.analytic.neg,by simp [h.origin],by simp [h.zero],
    h.eq.mono fun _ he => congrArg Neg.neg he⟩

lemma add (hg : Expansion g n v) : Expansion (fun x => f x + g x) n (fun t => u t + v t) :=
  ⟨h.pos,h.analytic.fun_add hg.analytic,by simp [h.origin,hg.origin],by simp [h.zero,hg.zero],
    (h.eq.and hg.eq).mono fun _ he => congrArg₂ (· + ·) he.1 he.2⟩

lemma lead (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r) :
    ∃ k : ℕ, 0 < k ∧ ∃ c, 0 < c ∧ Leading k u c := by
  obtain ⟨k,c,hc,hk⟩ := Param.positive_lead h.analytic
    (((Param.pow_near h.pos).eventually hp).and h.eq |>.mono fun _ hs => hs.1.trans_eq hs.2)
  refine ⟨k,?_,c,hc,hk⟩
  by_contra! he
  obtain ⟨w,_,rfl,hw⟩ := hk
  exact hc.ne (by simpa [Nat.eq_zero_of_le_zero he,h.zero] using hw.self_of_nhds)

end Expansion

lemma Puiseux.zero (h : Puiseux f) : f 0 = 0 := by
  obtain ⟨_,_,h⟩ := h
  exact h.origin

lemma Puiseux.limit (h : Puiseux f) : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨_,_,h⟩ := h
  exact h.limit

lemma Puiseux.neg (h : Puiseux f) : Puiseux (fun x => -f x) := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,h.neg⟩

lemma Puiseux.common (h : Puiseux f) (hg : Puiseux g) :
    ∃ n u v, Expansion f n u ∧ Expansion g n v := by
  obtain ⟨n,u,h⟩ := h
  obtain ⟨m,v,hg⟩ := hg
  refine ⟨_,_,fun t => v (t^n),h.refine_by hg.pos,?_⟩
  rw [Nat.mul_comm]
  exact hg.refine_by h.pos

lemma Puiseux.add (h : Puiseux f) (hg : Puiseux g) : Puiseux (fun x => f x + g x) := by
  obtain ⟨_,_,_,h,hg⟩ := h.common hg
  exact ⟨_,_,h.add hg⟩

lemma Puiseux.sub (h : Puiseux f) (hg : Puiseux g) : Puiseux (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

end RayHeight
end STLC3
