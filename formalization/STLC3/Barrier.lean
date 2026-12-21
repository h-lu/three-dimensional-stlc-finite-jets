/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Comparison
public import STLC3.Reachable
public import STLC3.Vertices
import STLC3.Concatenation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {E : H →L[ℝ] ℝ} {K T : ℝ}

/-- A cone inequality with a linear error in the displacement. The
functional may vanish. The argument uses a norming functional only
at one point of maximum norm. -/
theorem ac_barrier {f : ℝ → H} (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hf₀ : f 0 = 0) (hT : 0 ≤ T) (hK : 0 ≤ K) (hsmall : K*T < 1)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ v, HasDerivAt f v t ∧
      ‖v‖ ≤ E v + K * ‖f t‖) (he : E (f T) ≤ 0) : ∀ s ∈ Icc 0 T, f s = 0 := by
  have hc := hf.continuousOn.mono Icc_subset_uIcc
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc.norm
  obtain ⟨L,hL,hl⟩ := exists_dual_vector'' ℝ (f s)
  have hd' (D : H →L[ℝ] ℝ) (hD : ‖D‖ ≤ 1) :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), -(K*‖f s‖) ≤ deriv ((E-D) ∘ f) t := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with t ht ht'
    obtain ⟨v,hv,hv'⟩ := ht
    rw [((E-D).hasFDerivAt.comp_hasDerivAt _ hv).deriv,sub_apply]
    have h₁ := (D.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hD)
    have h₂ : D v ≤ ‖v‖ := (le_abs_self _).trans h₁
    linarith [mul_le_mul_of_nonneg_left (show ‖f t‖ ≤ ‖f s‖ from hm ht') hK]
  have hac (D : H →L[ℝ] ℝ) := (E-D).lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have ha := ac_lower (hac L) (hd' L hL) le_rfl hs.1 hs.2
  have hb := ac_lower (hac 0) (hd' 0 (by simp)) hs.1 hs.2 le_rfl
  simp only [Function.comp_apply,sub_apply,hf₀,map_zero,hl,
    RCLike.ofReal_real_eq_id,id_eq,zero_apply] at ha hb
  have hz : ‖f s‖ = 0 := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_right hsmall (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
    linarith
  intro t ht
  exact norm_le_zero_iff.mp ((show ‖f t‖ ≤ ‖f s‖ from hm ht).trans_eq hz)

namespace System
variable {m : ℕ} {X : System m} {W : State → H}

lemma vertex_barrier {q : State} {u : Input m} (hu : InCube u)
    (h : ∀ i, ‖fderiv ℝ W q (X.vertex i q)‖ ≤
      E (fderiv ℝ W q (X.vertex i q)) + K * ‖W q‖) :
    ‖fderiv ℝ W q (X.velocity u q)‖ ≤ E (fderiv ℝ W q (X.velocity u q)) + K * ‖W q‖ := by
  have hw := weight_simplex hu
  rw [X.velocity_eq_vertices hu, map_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  let A := fderiv ℝ W q
  calc
    _ ≤ ∑ i, weight u i * (E (A (X.vertex i q)) + K * ‖W q‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Real.norm_of_nonneg (hw.nonneg i)]
      exact mul_le_mul_of_nonneg_left (h i) (hw.nonneg i)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw.sum,one_mul,
        map_smul,smul_eq_mul,A]

theorem STLC.barrier [CompleteSpace H] (hst : X.STLC) (hw : AnalyticAt ℝ W 0) (hw₀ : W 0 = 0) (hK : 0 ≤ K)
    (hd : ∀ᶠ q in 𝓝 (0:State), ∀ i, ‖fderiv ℝ W q (X.vertex i q)‖ ≤
      E (fderiv ℝ W q (X.vertex i q)) + K * ‖W q‖) :
    ∀ᶠ q in 𝓝 (0:State), E (W q) ≤ 0 → W q = 0 := by
  obtain ⟨_,U,hU,hl⟩ := hw.contDiffAt.exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hd.and (hw.eventually_analyticAt.and (show ∀ᶠ q in 𝓝 0, q ∈ U from hU)))
  let B := X.region
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), B.M*t < r :=
    ((show ContinuousAt (fun t => B.M*t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa using hr)
  have hs' : ∀ᶠ t in 𝓝[>] (0:ℝ), K*t < 1 :=
    ((show ContinuousAt (fun t => K*t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simp)
  obtain ⟨t,ht,ht',ht''⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ),
    t ∈ Ioo 0 B.horizon from Ioo_mem_nhdsGT B.horizon_pos) (hs.and hs')).exists
  have hm := mem_interior_iff_mem_nhds.mp (stlc_iff_all.mp hst t ht.1)
  filter_upwards [hm] with q hq he
  obtain ⟨τ,hτ,hτ',u,p,hu,hp,rfl⟩ := hq
  have ha (s : ℝ) (hs₀ : s ∈ Icc 0 τ) : p s ∈ Metric.ball (0:State) r := by
    rw [mem_ball,dist_zero_right]
    exact (hp.from_zero B hu (by simpa using B.zero_small (hτ'.trans_lt ht.2)) hs₀).trans_lt
      ((mul_le_mul_of_nonneg_left (hs₀.2.trans hτ') B.Mpos.le).trans_lt ht')
  have hmap : MapsTo p (uIcc 0 τ) U := by
    rw [uIcc_of_le hτ]
    exact fun s hs₀ => (hb _ (ha s hs₀)).2.2
  have hac := hl.comp_absolutelyContinuousOnInterval hmap hp.ac
  have hinit : (W ∘ p) 0 = 0 := by simp [hp.initial,hw₀]
  apply ac_barrier hac hinit hτ hK ((mul_le_mul_of_nonneg_left hτ' hK).trans_lt ht'')
    _ he τ (right_mem_Icc.mpr hτ)
  filter_upwards [hp.equation,ae_restrict_mem measurableSet_Icc] with s hds hs₀
  obtain ⟨hd',hw',_⟩ := hb _ (ha s hs₀)
  exact ⟨_,hw'.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hds,
    vertex_barrier (hu.2 _ hs₀) hd'⟩

end System
end STLC3
