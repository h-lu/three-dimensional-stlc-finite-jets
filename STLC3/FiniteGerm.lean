/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularExact
public import STLC3.RegODE
public import STLC3.RadialArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

/-- Bounded Puiseux germs on the positive side. The value at zero may
be chosen independently. -/
structure FiniteGerm (f : ℝ → ℝ) : Prop where
  known : one.known f
  finite : ∃ x, Tendsto f (𝓝[>] 0) (𝓝 x)

lemma root_known (hd : 0 < d) : one.known (root d) :=
  one.root hd identity self_mem_nhdsWithin

lemma from_power (hd : 0 < d) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = g s) :
    FiniteGerm f ∧ Tendsto f (𝓝[>] 0) (𝓝 (g 0)) := by
  have ht := (root_near hd).mono_right nhdsWithin_le_nhds
  have hh : (fun s => g (root d s)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [(root_near hd).eventually he,self_mem_nhdsWithin] with s hs hp
    rwa [root_pow hd (le_of_lt hp),eq_comm] at hs
  have hl := (hg.continuousAt.tendsto.comp ht).congr' hh
  exact ⟨⟨one.congr ((one.tuple_scalar (root_known hd)).call ht hg) hh,_,hl⟩,hl⟩

lemma from_analytic (hg : AnalyticAt ℝ g 0) : FiniteGerm g :=
  (from_power (f := g) (d := 1) one_pos hg (by simp)).1

namespace FiniteGerm
lemma of_bound (hf : one.known f) (h : ∀ᶠ s in 𝓝[>] (0:ℝ), |f s| ≤ C) :
    FiniteGerm f := ⟨hf,one.limit hf h⟩

lemma const (x : ℝ) : FiniteGerm (fun _ => x) :=
  ⟨one.const x,x,tendsto_const_nhds⟩

lemma add (hf : FiniteGerm f) (hg : FiniteGerm g) :
    FiniteGerm (fun s => f s+g s) := by
  obtain ⟨_,hh⟩ := hf.finite
  obtain ⟨_,he⟩ := hg.finite
  exact ⟨one.add hf.known hg.known,_,hh.add he⟩

lemma sub (hf : FiniteGerm f) (hg : FiniteGerm g) :
    FiniteGerm (fun s => f s-g s) := by
  obtain ⟨_,hh⟩ := hf.finite
  obtain ⟨_,he⟩ := hg.finite
  exact ⟨one.sub hf.known hg.known,_,hh.sub he⟩

lemma mul (hf : FiniteGerm f) (hg : FiniteGerm g) :
    FiniteGerm (fun s => f s*g s) := by
  obtain ⟨_,hh⟩ := hf.finite
  obtain ⟨_,he⟩ := hg.finite
  exact ⟨one.mul hf.known hg.known,_,hh.mul he⟩

lemma change (hf : FiniteGerm f) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = g s := by
  obtain ⟨_,ht⟩ := hf.finite
  obtain ⟨d,hd,g,hg,_,he⟩ := scalar_reparam hf.known ht
  exact ⟨d,hd,g,hg,he⟩

lemma euler (hf : FiniteGerm f) : FiniteGerm (radial f) ∧
    Tendsto (radial f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d,hd,g,hg,he⟩ := hf.change
  have ht := from_power (f := radial f) hd
    ((radial_analytic hg).fun_div (analyticAt_const (v := (d:ℝ))) (by positivity))
    (chain_euler hd hf.known he)
  simpa only [radial_zero,zero_div] using ht

lemma log_derivative (hf : FiniteGerm f) (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (fun s => radial f s / f s) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨d,hd,g,hg,he⟩ := hf.change
  have hu : ∃ b : ℝ, 0 ≤ b ∧ Tendsto (fun s => radial g s / g s) (𝓝[>] 0) (𝓝 b) := by
    by_cases hz : g 0 = 0
    · obtain ⟨k,a,ha,hk⟩ := Leading.exists_of_nonzero hg (by
        intro hv
        obtain ⟨s,hs,ht,hv'⟩ :=
          (he.and (((powers hd).eventually hn).and (hv.filter_mono nhdsWithin_le_nhds))).exists
        exact ht (hs.trans hv'))
      have hr := (hk.euler (hk.positive_degree ha hz)).quotient hk ha
      refine ⟨k,Nat.cast_nonneg _,?_⟩
      simpa only [smul_eq_mul,← div_eq_inv_mul,mul_div_cancel_right₀ _ ha] using! hr
    have ht := (radial_analytic hg).continuousAt.tendsto.div hg.continuousAt.tendsto hz
    rw [radial_zero,zero_div] at ht
    exact ⟨0,le_rfl,ht.mono_left nhdsWithin_le_nhds⟩
  obtain ⟨b,hb,hu⟩ := hu
  refine ⟨b/d,by positivity,?_⟩
  have hl : Tendsto (fun s => radial f (s^d) / f (s^d)) (𝓝[>] 0) (𝓝 (b/d)) := by
    refine (hu.div_const (d:ℝ)).congr' ?_
    filter_upwards [chain_euler hd hf.known he,he] with s hs ht
    rw [ht,radial,smul_eq_mul,radial,smul_eq_mul,hs,div_right_comm]
  refine (hl.comp (root_near hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply,root_pow hd (le_of_lt hs)]

end FiniteGerm
end Singular
end STLC3
