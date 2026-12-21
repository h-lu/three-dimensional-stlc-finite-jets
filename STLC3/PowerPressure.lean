/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PressureDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Division
open Tame Tame.Radius Singular
variable {f g : Pair → ℝ} {C s r : ℝ} {k n : ℕ}

open RayHeight
variable {T Z U : Pair → ℝ} {H : ℝ → ℝ} {d : ℕ} {p : Pair}

def powers (n : ℕ) (p : Pair) := (p.1^n,p.2^n)

lemma powers_analytic (n : ℕ) : AnalyticAt ℝ (powers n) 0 :=
  ((analytic_fst _).fun_pow n).prod ((analytic_snd _).fun_pow n)

lemma powers_zero (hn : 0 < n) : powers n 0 = 0 :=
  Prod.ext (zero_pow hn.ne') (zero_pow hn.ne')

lemma powers_limit (hn : 0 < n) : Tendsto (powers n) (𝓝 0) (𝓝 0) := by
  have hh := (powers_analytic n).continuousAt.tendsto
  rwa [powers_zero hn] at hh

def seed (U : Pair → ℝ) (k n : ℕ) (p : Pair) :=
  (p.1*p.2^k) * root n (U (powers n p))

lemma seed_analytic (ha : AnalyticAt ℝ U 0) (hu : 0 < U 0) (hn : 0 < n) (k : ℕ) :
    AnalyticAt ℝ (seed U k n) 0 := by
  have hr : AnalyticAt ℝ (root n) (U 0) := real_power_analytic hu _
  exact ((analytic_fst _).fun_mul ((analytic_snd _).fun_pow _)).fun_mul
    (hr.comp_of_eq (f := U ∘ powers n) (ha.comp_of_eq (powers_analytic n) (powers_zero hn)) (by simp [powers_zero hn]))

lemma seed_pow (hp : 0 < p.1) (hq : 0 < p.2) (hn : 0 < n) (hu : 0 < U (powers n p))
    (k : ℕ) :
    0 < seed U k n p ∧ (seed U k n p)^n =
      (powers n p).1 * (powers n p).2^k * U (powers n p) := by
  unfold seed
  refine ⟨mul_pos (mul_pos hp (pow_pos hq _)) (root_pos n hu),?_⟩
  rw [mul_pow,root_pow hn hu.le,mul_pow,← pow_mul,mul_comm k, pow_mul]
  rfl

lemma analytic_height (ha : AnalyticAt ℝ U 0) (hu : 0 < U 0)
    (ht : ∀ᶠ p in 𝓝 (0:Pair), T p = p.1 * p.2^k * U p) (hH : FiniteGerm H) :
    ∃ n : ℕ, 0 < n ∧ ∃ G : Pair → ℝ, AnalyticAt ℝ G 0 ∧ (∀ r, G (0,r) = 0) ∧
      ∀ᶠ p in 𝓝 (0:Pair), 0 < p.1 → 0 < p.2 →
        0 < T (powers n p) ∧ G p = height H (T (powers n p)) := by
  obtain ⟨n,hn,g,hg,he⟩ := hH.change
  have hh := seed_analytic ha hu hn k
  have hz : seed U k n 0 = 0 := by simp [seed]
  have hl := hh.continuousAt.tendsto
  rw [hz] at hl
  refine ⟨n,hn,fun p => (seed U k n p)^n * g (seed U k n p),
    (hh.fun_pow _).fun_mul (hg.comp_of_eq hh hz),fun r => by simp [seed,zero_pow hn.ne'],?_⟩
  filter_upwards [(powers_limit hn).eventually ht,
    (powers_limit hn).eventually (ha.continuousAt.eventually_const_lt hu),
    hl.eventually (eventually_nhdsWithin_iff.mp he)] with p ht' hp he' hs hr
  obtain ⟨hx,hy⟩ := seed_pow hs hr hn hp k
  rw [ht',← hy]
  exact ⟨pow_pos hx _,congrArg ((seed U k n p)^n * ·) (he' hx).symm⟩

end Division
end STLC3
