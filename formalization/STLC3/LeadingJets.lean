/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoRealization
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Leading
variable {f : ℝ → ℝ} {k : ℕ} {a : ℝ}

theorem iterated (h : Leading k f a) : iteratedDeriv k f 0 = k.factorial*a := by
  induction k generalizing f a with
  | zero =>
    obtain ⟨g,_,hg,h⟩ := h
    simpa [hg] using h.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ',ih h.deriv,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,smul_eq_mul]
    ring

theorem jets (hf : AnalyticAt ℝ f 0) :
    Leading k f 0 ↔ ∀ n ≤ k, iteratedDeriv n f 0 = 0 := by
  constructor
  · intro h n hn
    rcases hn.eq_or_lt with rfl|hn
    · rw [h.iterated,mul_zero]
    rw [(h.mono hn).iterated,mul_zero]
  intro he
  induction k with
  | zero =>
    exact ⟨f,hf,by simpa using he 0 le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := (ih fun i hi => he i (hi.trans (Nat.le_succ _))).upgrade
    have hv := he (n+1) le_rfl
    rw [h.iterated] at hv
    rwa [(mul_eq_zero.mp hv).resolve_left (by positivity)] at h

end Leading

namespace Tame.Radius
variable {F A : ℝ × ℝ → ℝ} {d m k : ℕ} {x y r : ℝ}

lemma Extends.slice (h : Extends F d m A x) :
    AnalyticAt ℝ (fun t => A (x,t)) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (t^d)^m * F (x,t^d) = A (x,t) := by
  have ht : AnalyticAt ℝ (fun t : ℝ => (x,t)) 0 := analyticAt_const.prod analyticAt_id
  refine ⟨h.1.comp ht,?_⟩
  filter_upwards [(ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually h.2,
    self_mem_nhdsWithin] with t he hp
  exact he hp

lemma Extends.equal_jets (hx : Extends F d m A x) (hy : Extends F d m A y) (hd : 0 < d) :
    Tendsto (fun r => (F (x,r)-F (y,r))/r^k) (𝓝[>] (0:ℝ)) (𝓝 0) ↔
      ∀ n ≤ d*(m+k), coefficient A n x = coefficient A n y := by
  obtain ⟨ha,he⟩ := hx.slice
  obtain ⟨hb,hf⟩ := hy.slice
  let f := fun t => A (x,t)-A (y,t)
  have hi : Leading (d*(m+k)) f 0 ↔
      ∀ n ≤ d*(m+k), coefficient A n x = coefficient A n y := by
    rw [Leading.jets (ha.fun_sub hb)]
    apply forall_congr'
    intro n
    apply forall_congr'
    intro _
    rw [iteratedDeriv_fun_sub ha.contDiffAt hb.contDiffAt,sub_eq_zero,coefficient,coefficient,
      div_left_inj₀ (by positivity)]
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (t^(d*(m+k)))⁻¹ • f t =
      (F (x,t^d)-F (y,t^d))/(t^d)^k := by
    filter_upwards [he,hf,self_mem_nhdsWithin] with t he hf hp
    change 0 < t at hp
    rw [smul_eq_mul,show f t = A (x,t)-A (y,t) from rfl,← he,← hf,← mul_sub,pow_mul,pow_add]
    field_simp
  rw [← hi]
  constructor
  · intro h
    exact Leading.of_scaled (ha.fun_sub hb) ((h.comp (powers hd)).congr' (ht.mono fun _ h => h.symm))
  intro h
  apply ((h.scaled.congr' ht).comp (RayHeight.root_near hd)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply,RayHeight.root_pow hd (show 0 < r from hr).le]
end Tame.Radius
end STLC3
