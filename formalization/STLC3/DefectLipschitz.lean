/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectPole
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

lemma lip_extension {V : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ B 0)
    (hl : PositiveLip V C) (hb : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → V p = B p) :
    ∃ b : ℝ, 0 < b ∧ Lip B b C := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ha.eventually_analyticAt.and hb)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl)
  let b := min (min δ 2) (r/2)
  have h₁ : 0 < b := lt_min (lt_min hδ (by norm_num)) (half_pos hr)
  have h₂ : b ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have h₃ : b ≤ 2 := (min_le_left ..).trans (min_le_right ..)
  have h₄ : b < r := (min_le_right ..).trans_lt (half_lt_self hr)
  refine ⟨b,h₁,?_⟩
  intro s hs x hx y hy
  have hmem (s : ℝ) (hs : s ∈ Icc 0 b) (x : ℝ) (hx : |x| ≤ b) :
      (s,x) ∈ closedBall (0:ℝ × ℝ) δ := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact max_le (hs.2.trans h₂) (hx.trans h₂)
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 b) :
      |B (t,x)-B (t,y)| ≤ C*|x-y| := by
    have h := hr' ⟨ht.1,ht.2.trans_lt h₄⟩ x (hx.trans h₃) y (hy.trans h₃)
    rw [← (hδ' (hmem t ⟨ht.1.le,ht.2⟩ _ hx)).2 ht.1,
      ← (hδ' (hmem t ⟨ht.1.le,ht.2⟩ _ hy)).2 ht.1]
    exact h
  rcases hs.1.eq_or_lt with h|h
  · subst s
    have hc (x) (hx : |x| ≤ b) : Tendsto (fun t => B (t,x)) (𝓝[>] 0) (𝓝 (B (0,x))) :=
      (hδ' (hmem _ hs _ hx)).1.continuousAt.tendsto.comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto (((hc x hx).sub (hc y hy)).abs)
      (show ∀ᶠ t in 𝓝[>] 0, _ from (eventually_mem_set.mpr
        (Ioc_mem_nhdsGT h₁)).mono hpos)
  exact hpos s ⟨h,hs.2⟩


def boosted (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (y : ℝ) (d N : ℕ) (p : ℝ × ℝ) :=
  (d:ℝ)*correction A f (p.1^d) (y+p.2) + (N:ℝ)*p.2

lemma Law.boost (H : Law A) (hf : FiniteGerm f)
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) (hd : 0 < d) (y : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ C < N ∧ PositiveLip (boosted A f y d N) C := by
  obtain ⟨a,ha,ht⟩ := H.choose_rate hf hn
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((d:ℝ)*(2+a))
  have h₁ := mul_nonneg h₀.le ha
  refine ⟨N,(N:ℝ)-d/2,by linarith,by linarith,?_⟩
  filter_upwards [(powers hd).eventually (H.variation_lip f (defect A f)),
    (powers hd).eventually (ht.eventually_le_const (lt_add_one a)),
    (powers hd).eventually (ht.eventually_const_le (show -(1:ℝ)/4 < a by linarith))]
    with s hs hu hv x _ z _
  let D := fun t => variation A f (defect A f) (s^d) (y+t)
  let L := (N:ℝ)-d*(1+rate A f (s^d))
  have hl : 0 ≤ L := by unfold L; linarith [mul_le_mul_of_nonneg_left hu h₀.le]
  have hm : L ≤ N-3*(d:ℝ)/4 := by
    unfold L; linarith [mul_le_mul_of_nonneg_left hv h₀.le]
  have hD : |D x-D z| ≤ |x-z|/4 := by
    simpa only [add_sub_add_left_eq_sub] using hs (y+x) (y+z)
  rw [show boosted A f y d N (s,x)-boosted A f y d N (s,z) =
      (d:ℝ)*(D x-D z)+L*(x-z) by unfold boosted correction D L; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos h₀,abs_of_nonneg hl]
  linarith only [mul_le_mul_of_nonneg_left hD h₀.le,mul_le_mul_of_nonneg_right hm
    (abs_nonneg (x-z))]

end Singular
end STLC3
