/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectPrepare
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

namespace Missing
variable (H : Missing A)

variable {S c : ℝ → ℝ}

include H in
lemma refine_tube (hg : FiniteGerm g) (hS : one.known S)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ tube A g s, |(y-c s)/S s| ≤ 1) :
    ∃ f, FiniteGerm f ∧ (∀ᶠ s in 𝓝[>] (0:ℝ), tube A f s ⊆ tube A g s) ∧
      Tendsto (fun s => defect A f s / S s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨y,_,hy⟩ := H.toLaw.improve hg (H.missing hg)
  have hh := H.toLaw.finite_shift hg y
  let f := shift A g y
  have ht := hy.abs
  rw [abs_zero] at ht
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), 4 * |defect A f s| ≤ |defect A g s| := by
    filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4),H.missing hg] with t he hn
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hn)] at he
    unfold f; linarith
  have hG : FiniteGerm (fun s => defect A g s / S s) := by
    refine FiniteGerm.of_bound (C := 2) (one.div (H.toLaw.residual hg).known hS) ?_
    filter_upwards [hb] with s hs
    have he : g s + defect A g s ∈ tube A g s := by
      change |g s + defect A g s-g s| ≤ _
      rw [add_sub_cancel_left]; linarith [abs_nonneg (defect A g s)]
    rw [show defect A g s / S s = ((g s+defect A g s)-c s)/S s-(g s-c s)/S s by ring]
    exact (abs_sub _ _).trans ((add_le_add (hs _ he) (hs _ (center_mem A g s))).trans
      (by norm_num))
  obtain ⟨b,hB⟩ := hG.finite
  refine ⟨f,hh,H.nested hg hh hd,?_⟩
  have hu := hy.mul hB
  rw [zero_mul] at hu
  refine hu.congr' ?_
  filter_upwards [H.missing hg] with s hs
  rw [← mul_div_assoc,div_mul_cancel₀ _ hs]

lemma moved_center (hf : FiniteGerm f) (hc : one.known c) (hS : one.known S)
    (hv : Tendsto (fun z => (z.2-c z.1)/S z.1) H.band (𝓝 0))
    (ht : Tendsto (fun s => defect A f s / S s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => (f s-c s)/S s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := H.ratio hf
  have he := hv.sub (hb.mul (ht.comp H.fst))
  rw [mul_zero,sub_zero] at he
  apply one.finite_limit (L := map Prod.fst H.band) H.fst (one.div (one.sub hf.known hc) hS)
  rw [tendsto_map'_iff]
  refine he.congr' ?_
  filter_upwards [H.fst.eventually (H.missing hf)] with z hz
  simp only [Function.comp_apply,← mul_div_assoc,div_mul_cancel₀ _ hz]
  ring

end Missing
end Singular
end STLC3
