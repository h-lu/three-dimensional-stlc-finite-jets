/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcProtected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace ArcFlow
open Division
variable {m e : ℕ} {X : System m} {v : Input m} {a : ℝ → ℝ}
    {Q : ℝ → State} {V : Field} {u : State}

variable {M : System.Move} {F : Frame} {α : ℝ} {p : ℝ → ℝ}

lemma at_axis {P : Pair → Prop} (h : ∀ᶠ z in 𝓝 (0:Pair), P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), P (t,s) := by
  rw [Prod.zero_eq_mk,nhds_prod_eq] at h
  exact (h.filter_mono (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)).curry

lemma at_zero {P : Pair → Prop} (h : ∀ᶠ z in 𝓝 (0:Pair), P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), P (t,0) :=
  ((show Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) from
    tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h).filter_mono nhdsWithin_le_nhds

lemma slice_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Pair → E} (h : AnalyticAt ℝ g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun s => g (t,s)) (𝓝[>] 0) (𝓝 (g (t,0))) := by
  filter_upwards [at_zero h.eventually_analyticAt] with t ht
  exact ht.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))

lemma Clock.right (D : Clock a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun s => D.run (t,s)) (𝓝[>] 0) (𝓝[>] 0) := by
  obtain ⟨R,hR,h₀,he⟩ := D.factor
  have hr := hR.continuousAt.tendsto.eventually_const_lt (show 0 < R 0 by rw [h₀]; exact one_pos)
  filter_upwards [slice_limit D.analytic,at_axis (he.and hr),
    D.fixed.filter_mono nhdsWithin_le_nhds] with t ht hh hf
  rw [hf] at ht
  refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with s hs hp
  rw [hs.1]
  exact mul_pos hp hs.2

/-- A finite menu admits the indicated constant-input arc. -/
def Allows (M : System.Move) (Q : ℝ → State) (X : System m) {v : Input m} (hv : InCube v) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
    M (t,Q s,X.evolve hv t (Q s))

lemma allows_vertex (Q : ℝ → State) (X : System m) (j : Label m) {μ : ℝ}
    (Z : Axis) (M : System.Move) (k : ℕ) :
    Allows ((System.Cut.options X Z μ M).many (k+1)) Q X (corner_cube j) := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Eventually.of_forall fun s => ⟨_,.inl ⟨j,t,right_mem_Icc.mpr (le_of_lt ht),rfl⟩,
    System.Cut.options_hold _ _ _ _ (le_of_lt ht) _ k⟩

/-- First-order comparison along the entire analytic arc. The price and
the transverse residual can vanish to arbitrarily high order. -/
theorem Protected.contact (h : Protected F α Q p M) (hQ : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    {hv : InCube v} (hm : Allows M Q X hv) (ha : AnalyticAt ℝ a 0)
    (hu : Leading e (residual Q (X.velocity v) a) u) {b : ℝ} (hp : Leading e p b) :
    F.gain α u 0 ≤ 0 := by
  obtain ⟨D⟩ := clock_exists F ha
  obtain ⟨H,hH,h₀,he⟩ := D.compare hQ hz hv hu
  obtain ⟨B,hB,_,hb⟩ := D.compose hp
  obtain ⟨A,hA,_,hh⟩ := hp
  obtain ⟨r,hr,hg⟩ := h.scaled
  have hl := hH.continuousAt.tendsto.comp
    (show Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[>] 0) (𝓝 0) from
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  rw [h₀] at hl
  apply le_of_tendsto (((gain_cont F α).tendsto _).comp hl)
  filter_upwards [hm,Ioo_mem_nhdsGT hr,D.right,at_axis (he.and hb),slice_limit hB,
    slice_limit hH] with t ht ht' hd h₁ h₂ h₃
  have hg' : F.gain α (t • H (t,0)) 0 ≤ 0 := by
    refine hg (τ := fun _ => t) (k := fun s => s^e) (y := fun s => X.evolve hv t (Q s))
      tendsto_id hd (h₃.const_smul t) (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h₂ ?_
    filter_upwards [ht,h₁,hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with s hs hx hy hs'
    refine ⟨Ioo_subset_Icc_self ht',hs,pow_pos hs' _,?_,hy,hx.2⟩
    rw [smul_smul,mul_comm]
    exact hx.1
  rw [gain_factor (show t • H (t,0) - 0 = t • H (t,0) from sub_zero _) ht'.1.le] at hg'
  exact nonpos_of_mul_nonpos_right hg' ht'.1

end ArcFlow
end STLC3
