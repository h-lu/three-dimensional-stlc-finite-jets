/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StraightAtlas
public import STLC3.ShortConflict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
open RayHeight Radius

variable {d : ℕ} {k : ℤ} {f g : ℝ → ℝ} {C a : ℝ}

/-- Dimensionless offset of the reference radius. -/
def dilate (z : ℝ × ℝ) := z.1*(1+z.2)
@[simp] lemma dilate_zero (r : ℝ) : dilate (r,0) = r := by simp [dilate]

lemma dilate_limit : Tendsto dilate (box tiny ℝ) (𝓝[>] 0) := by
  have hg : Tendsto (fun z : ℝ × ℝ => 1+z.2) (box tiny ℝ) (𝓝 1) := by
    simpa using (tendsto_snd (f := (tiny : Filter ℝ)) (g := 𝓝 (0:ℝ))).const_add (1:ℝ)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using! (tiny_limit.comp tendsto_fst).mul hg
  filter_upwards [tendsto_fst.eventually tiny_pos,hg.eventually_const_lt one_pos] with z h₁ h₂
  exact mul_pos h₁ h₂

lemma laurent_dilate (h : Laurent f d k) : Stable tiny (f ∘ dilate) := by
  obtain ⟨hd,u,hu,hu',he⟩ := h
  let A := fun z : ℝ × ℝ => root d z.1 ^ k * u (z.2*root d z.1)
  let g := fun z : ℝ × ℝ => f (z.2*z.1)
  have hr : AnalyticAt ℝ (root d) 1 := real_power_analytic one_pos _
  have h₁ : AnalyticAt ℝ (fun z : ℝ × ℝ => root d z.1) (1,0) :=
    hr.comp_of_eq (analytic_fst _) rfl
  have h₂ : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2*root d z.1) (1,0) :=
    (analytic_snd _).fun_mul h₁
  have hj : Joint g d k A 1 := by
    refine ⟨(h₁.fun_zpow (n := k) (root_pos d one_pos).ne').fun_mul
      (hu.comp_of_eq h₂ (zero_mul _)),?_⟩
    have ht : Tendsto (fun z : ℝ × ℝ => z.2*root d z.1) (𝓝 (1,0)) (𝓝 0) := by
      simpa using h₂.continuousAt.tendsto
    obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    filter_upwards [ht.eventually (gt_mem_nhds hr),continuousAt_fst.eventually
      (lt_mem_nhds (show (0:ℝ) < (1,(0:ℝ)).1 by norm_num))] with z hz hp hv
    have hh := hs ⟨mul_pos hv (root_pos d hp),hz⟩
    change f ((z.2*root d z.1)^d) = (z.2*root d z.1)^k * u (z.2*root d z.1) at hh
    rw [mul_pow,root_pow hd hp.le,mul_zpow,mul_assoc] at hh
    exact hh
  have hn : A (1,0) ≠ 0 := by simp [A,root,hu']
  exact joint_stable hd hj hn

theorem radius_stable (h : one.known f) : Stable tiny (f ∘ dilate) := by
  rcases series h with h|⟨d,k,h⟩
  · refine ⟨_,pack_const tiny ℝ 1,tendsto_const_nhds,?_⟩
    filter_upwards [dilate_limit.eventually h,tendsto_fst.eventually (h.filter_mono tiny_le)]
      with z h₁ h₂
    simp [h₁,h₂]
  exact laurent_dilate h

end Tame.Preparation
end STLC3
