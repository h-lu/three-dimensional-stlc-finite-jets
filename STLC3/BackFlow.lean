/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OuterGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}


abbrev stageNear : Filter Pair := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:ℝ)

def back (A H : ℝ → ℝ) (p : Pair) := D.ride hv (D.target A H p.1) (-p.2)
def traceFrom (p : Pair × Pair) := D.ride hv (D.I (p.1.2,p.2)) (-p.1.1)

lemma traceFrom_an : AnalyticAt ℝ (D.traceFrom hv) 0 := by
  have h : AnalyticAt ℝ (fun p : Pair × Pair => (p.1.2,p.2)) 0 :=
    ((analytic_snd _).comp (analytic_fst _)).prod (analytic_snd _)
  have hg : AnalyticAt ℝ (fun p : Pair × Pair =>
      X.evolve hv (-p.1.1) (D.I (p.1.2,p.2))) 0 :=
    X.evolve_comp_analytic hv ((analytic_fst _).comp (analytic_fst _)).neg
      (D.inv.regular.comp_of_eq h rfl) (neg_zero) D.inv.zero
  apply D.Y.analytic.comp_of_eq hg
  change X.evolve hv (-(0:ℝ)) (D.I 0) = 0
  simp [D.inv.zero]

variable {D hv}

lemma stage_time : Tendsto (@Prod.fst ℝ ℝ) stageNear (𝓝[>] 0) :=
  tendsto_fst

lemma stage_length : Tendsto (@Prod.snd ℝ ℝ) stageNear (𝓝 0) :=
  tendsto_snd

lemma under_cap {P : Pair → Prop} (hp : ∀ᶠ p in stageNear, P p)
    (ht : Tendsto T (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 (T t), P (t,s) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hp
  obtain ⟨r,b,hh,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [eventually_mem_set.mpr hU,ht.eventually_lt_const hh.2] with t ht he s hs
  exact hUV ⟨ht,hr ⟨hh.1.trans_le hs.1,hs.2.trans_lt he⟩⟩

lemma Outer.back_error (ha : Outer k C A H) (D : Channel F X i) (hv : InCube v) :
    ∃ E : Pair → Space, ∃ w : Space, Tendsto E stageNear (𝓝 w) ∧
      ∀ᶠ p in stageNear, D.back hv A H p - D.track hv (-p.2,A p.1) = p.1 • E p := by
  obtain ⟨J,hJ,_,hj⟩ := factor_state (D.traceFrom_an hv)
  let R := fun p : Pair => ((p.2,A p.1), (p.1,Singular.height H p.1), (0:Pair))
  have hr : Tendsto R stageNear (𝓝 0) := by
    have ht := stage_time.mono_right nhdsWithin_le_nhds
    exact (stage_length.prodMk_nhds (ha.close₀.comp stage_time)).prodMk_nhds
      ((ht.prodMk_nhds (ha.finite.height_limit.comp stage_time)).prodMk_nhds tendsto_const_nhds)
  obtain ⟨a,hh⟩ := ha.finite.finite
  have hc : Continuous (fun p : (Pair →L[ℝ] Space) × Pair => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨fun p => J (R p) (1,H p.1),J 0 (1,a),
    hc.continuousAt.tendsto.comp ((hJ.continuousAt.tendsto.comp hr).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (hh.comp stage_time))),?_⟩
  filter_upwards [hr.eventually hj] with p he
  change D.back hv A H p - D.track hv (-p.2,A p.1) =
    J (R p) ((p.1,Singular.height H p.1) - 0) at he
  rw [he,sub_zero,← map_smul]
  simp [Prod.smul_mk,Singular.height]


namespace Outward
variable (O : D.Outward v k c e) (hv : InCube v)
include O

lemma back_scale (ha : Outer k C A H) :
    ∃ (R : Pair → ℝ) (U : Pair → Pair), Tendsto R stageNear (𝓝 1) ∧
      Tendsto U stageNear (𝓝 0) ∧
      ∀ᶠ p in stageNear, (D.back hv A H p).1 = A p.1 * R p ∧
        (D.back hv A H p).2 = (A p.1)^k • U p := by
  obtain ⟨E,w,hE,he⟩ := ha.back_error D hv
  obtain ⟨f,hf,hf₀,hf'⟩ := D.track_factor hv O.rest
  obtain ⟨g,hg,_,hg'⟩ := D.track_forcing hv O.rest O.leading
  let S := fun p : Pair => (-p.2,A p.1)
  have hS : Tendsto S stageNear (𝓝 0) :=
    (by simpa only [neg_zero] using! stage_length.neg : Tendsto (fun p => -p.2) stageNear (𝓝 0)
    ).prodMk_nhds (ha.close₀.comp stage_time)
  refine ⟨fun p => f (S p) + p.1/A p.1*(E p).1,
    fun p => -p.2 • g (S p) + (p.1/A p.1^k) • (E p).2,?_,?_,?_⟩
  · simpa only [hf₀,zero_mul,add_zero] using!
      (hf.continuousAt.tendsto.comp hS).add (((ha.first_small O.pos).comp stage_time).mul (continuousAt_fst.tendsto.comp hE))
  · simpa only [neg_zero,zero_smul,add_zero] using!
      (stage_length.neg.smul (hg.continuousAt.tendsto.comp hS)).add
        ((ha.small.comp stage_time).smul (continuousAt_snd.tendsto.comp hE))
  filter_upwards [he,hS.eventually hf',hS.eventually hg',stage_time.eventually ha.pos]
    with p he hx ht hp
  rw [sub_eq_iff_eq_add.mp he]
  change (_ + (D.track hv (S p)).1 = _) ∧ (_ + (D.track hv (S p)).2 = _)
  rw [hx,ht,mul_add,smul_add,smul_smul,smul_smul]
  dsimp only [S,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · field_simp
    ring
  · rw [mul_div_cancel₀ _ (pow_pos hp k).ne',mul_comm _ (-p.2),add_comm]

end Outward
end Channel
end MonotoneChart
end STLC3
