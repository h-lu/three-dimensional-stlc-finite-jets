/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Average
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G]

/-- Estimate the error of the displacement under a simultaneous change of
coefficient and initial state, using only analyticity at the origin. -/
theorem mixed {f : E × H → G} (hf : AnalyticAt ℝ f 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : (E × H) × (E × H)),
      ‖(f z.1 - f (0,z.1.2)) - (f z.2 - f (0,z.2.2))‖ ≤
        C * (‖z.1.1 - z.2.1‖ + ‖z.1.1‖ * ‖z.1.2-z.2.2‖) := by
  obtain ⟨D,hD,_,he⟩ := factor hf
  obtain ⟨k,U,hU,hk⟩ := hD.contDiffAt.exists_lipschitzOnWith
  obtain ⟨k',V,hV,hk'⟩ := hf.contDiffAt.exists_lipschitzOnWith
  let g : (E × H) × (E × H) → (E × H) × (E × H) := fun z => (z.1,(z.1.1,z.2.2))
  let b : (E × H) × (E × H) → (E × H) × (E × H) := fun z => ((0,z.1.2),(0,z.2.2))
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    exact (show Continuous g by unfold g; fun_prop).tendsto _
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    exact (show Continuous b by unfold b; fun_prop).tendsto _
  have ht : Tendsto (fun z : (E × H) × (E × H) => (z.1.1,z.2.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.fst.tendsto.prodMk_nhds continuousAt_snd.snd.tendsto
  refine ⟨(k:ℝ)+k'+1, by positivity, ?_⟩
  filter_upwards [hg.eventually he,hb.eventually he,hg.eventually hU,hb.eventually hU,
    ht.eventually hV,continuousAt_snd.tendsto.eventually hV] with z h₁ h₂ hu hu' hv hv'
  have hp : ‖g z - b z‖ ≤ ‖z.1.1‖ := by simp [g,b,Prod.norm_def]
  have hq := hk.norm_sub_le_of_le hu hu' hp
  have hr := hk'.norm_sub_le_of_le hv hv' (show ‖(z.1.1,z.2.2) - z.2‖ ≤ ‖z.1.1 - z.2.1‖ by
    simp [Prod.norm_def])
  have hd := (D (g z) - D (b z)).le_of_opNorm_le hq ((0:E),z.1.2-z.2.2)
  have hx : (g z).1 - (g z).2 = ((0:E),z.1.2-z.2.2) := by ext <;> simp [g]
  have hy : (b z).1 - (b z).2 = ((0:E),z.1.2-z.2.2) := by simp [b]
  change f (g z).1 - f (g z).2 = D (g z) ((g z).1 - (g z).2) at h₁
  change f (b z).1 - f (b z).2 = D (b z) ((b z).1 - (b z).2) at h₂
  rw [hx] at h₁
  rw [hy] at h₂
  rw [sub_apply,← h₁,← h₂,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hd
  have hw : (f z.1 - f (0,z.1.2)) - (f z.2 - f (0,z.2.2)) =
      ((f (g z).1 - f (g z).2) - (f (b z).1 - f (b z).2)) + (f (z.1.1,z.2.2) - f z.2) := by
    dsimp only [g,b]
    abel
  rw [hw]
  apply (norm_add_le _ _).trans
  apply (add_le_add hd hr).trans
  have h₃ : (k:ℝ) ≤ (k:ℝ)+k'+1 := by linarith [k'.coe_nonneg]
  have h₄ : (k':ℝ) ≤ (k:ℝ)+k'+1 := by linarith [k.coe_nonneg]
  rw [mul_add,add_comm ( _ * ‖z.1.1 - z.2.1‖),mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h₃ (by positivity))
    (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))

end Average
end STLC3
