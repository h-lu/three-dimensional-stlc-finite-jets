/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JetNorm
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {p : E} {f : E × H → ℝ} {a : E → ℝ}

/-- Every sufficiently small test region in the variable controls this
coefficient uniformly over a parameter neighbourhood. -/
def Observed (f : E × H → ℝ) (p : E) (a : E → ℝ) :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p,
    ∃ h : H, ‖h‖ < r ∧ |a x| ≤ C * |f (x,h)|

def Split (f : E × H → ℝ) (p : E) :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → E → ℝ) (b : ι → E × H → ℝ),
    (∀ i, AnalyticAt ℝ (a i) p) ∧ (∀ i, AnalyticAt ℝ (b i) (p,0)) ∧
    (∀ i, Observed f p (a i)) ∧
    ∀ᶠ z in 𝓝 (p,(0:H)), f z = ∑ i, a i z.1 * b i z

omit [NormedSpace ℝ E] [NormedSpace ℝ H] [NormedSpace ℝ W] in
lemma Observed.trans {F : E × (H × W) → ℝ} (ha : Observed f p a)
    (hF : Observed (fun z : (E × H) × W => F (z.1.1,z.1.2,z.2)) (p,0) f) :
    Observed F p a := by
  intro r hr
  obtain ⟨D,hD,h₁⟩ := hF r hr
  obtain ⟨s,hs,h₂⟩ := Metric.eventually_nhds_iff_ball.mp h₁
  obtain ⟨C,hC,h₃⟩ := ha _ (lt_min hr hs)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [h₃,ball_mem_nhds p hs] with x hx hx'
  obtain ⟨h,hh,he⟩ := hx
  obtain ⟨u,hu,hf⟩ := h₂ (x,h) (by
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt hx' (lt_min_iff.mp hh).2)
  refine ⟨(h,u),by rw [Prod.norm_def]; exact max_lt (lt_min_iff.mp hh).1 hu,?_⟩
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hf hC.le)

omit [NormedSpace ℝ E] in
lemma Observed.change (e : W ≃L[ℝ] H)
    (ha : Observed (fun z : E × W => f (z.1,e z.2)) p a) : Observed f p a := by
  intro r hr
  have ht := e.continuous.tendsto 0
  rw [map_zero] at ht
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually (ball_mem_nhds _ hr))
  obtain ⟨C,hC,he⟩ := ha _ hs
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with x hx
  obtain ⟨w,hw,hh⟩ := hx
  exact ⟨e w,by simpa using h w (by simpa using hw),hh⟩

lemma Split.change (e : W ≃L[ℝ] H)
    (h : Split (fun z : E × W => f (z.1,e z.2)) p) : Split f p := by
  obtain ⟨ι,ht,a,b,ha,hb,hc,he⟩ := h
  let g := fun z : E × H => (z.1,e.symm z.2)
  have hg : AnalyticAt ℝ g (p,0) :=
    (analytic_fst _).prod ((e.symm.toContinuousLinearMap.analyticAt _).comp (analytic_snd _))
  have hg₀ : g (p,0) = (p,0) := by simp [g]
  refine ⟨ι,ht,a,fun i => b i ∘ g,ha,fun i => (hb i).comp_of_eq hg hg₀,
    fun i => (hc i).change e,?_⟩
  have ht := hg.continuousAt.tendsto
  rw [hg₀] at ht
  filter_upwards [ht.eventually he] with z hz
  simpa [g] using hz

lemma Split.trivial [Subsingleton H] (hf : AnalyticAt ℝ f (p,0)) : Split f p := by
  refine ⟨Unit,inferInstance,fun _ x => f (x,0),fun _ _ => 1,
    fun _ => hf.comp (x := p) (f := fun x => (x,(0:H))) (analyticAt_id.prod analyticAt_const),
    fun _ => analyticAt_const,?_,?_⟩
  · intro i r hr
    exact ⟨1,one_pos,Eventually.of_forall fun x => ⟨0,by simpa using hr,by simp⟩⟩
  exact Eventually.of_forall (by rintro ⟨x,y⟩; simp [Subsingleton.elim y 0])

end AnalyticGerm
end STLC3
