/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectionLift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Polynomial
variable {A E H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set A} {ι : Type*} [Finite ι] {a : A} {d v : H} {b : Data A E}
    {U : Set (Data A H)} {f : ι → Data A H → ℝ} {R : E × ℝ → H}

def Axis (f : Data A H → ℝ) (a : A) (d v : H) :=
  ∃ g : Data A H → ℝ, AnalyticAt ℝ g ((a,d),0) ∧
    ((∀ᶠ w in 𝓝 ((a,d),(0:ℝ)), g w = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), g ((a,d+t • v),0) = 0) ∧
    ∀ᶠ w in 𝓝 ((a,d),(0:ℝ)), 0 < w.2 → SignType.sign (f w) = SignType.sign (g w)

lemma axis [Nontrivial H] (h : ∀ i, Ready (f i) (a,d)) :
    ∃ v : H, v ≠ 0 ∧ ∀ i, Axis (f i) a d v := by
  choose g hg hz he using h
  let L := fun z : H => ((a,d+z),(0:ℝ))
  have hl : AnalyticAt ℝ L 0 :=
    (analyticAt_const.prod (analyticAt_const.fun_add analyticAt_id)).prod analyticAt_const
  obtain ⟨v,hv,hv'⟩ := Sturm.regular_axis (f := fun i => g i ∘ L)
    (fun i => (hg i).comp_of_eq hl (by simp [L]))
  refine ⟨v,hv,fun i => ⟨g i,hg i,?_,he i⟩⟩
  rcases hz i with h|h
  · exact Or.inl h
  right
  apply (hv' i).resolve_left
  intro he
  have ht : Tendsto (fun z => z-d) (𝓝 d) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z => z-d) d by fun_prop).tendsto
  exact h (by simpa [L,Function.comp_def] using ht.eventually he)

def shifted (R : E × ℝ → H) (b : Data A E) (w : Data A E × ℝ) :=
  rebuild R (w.1+b) w.2

lemma analytic_shifted (hr : ∀ z, AnalyticAt ℝ R z) (b : Data A E) :
    AnalyticAt ℝ (shifted R b) 0 := by
  have h := (analytic_fst (0:Data A E × ℝ)).fun_add (analyticAt_const (v := b))
  have h₁ := (analytic_fst _).comp h
  exact (((analytic_fst _).comp h₁).prod ((hr _).comp
    (((analytic_snd _).comp h₁).prod (analytic_snd _)))).prod ((analytic_snd _).comp h)

variable [CompleteSpace A] [CompleteSpace E]

theorem prepare_chart {e : E} (h : ∀ i, Axis (f i) a d v)
    (hU : U ∈ 𝓝 ((a,d),(0:ℝ))) (hr : ∀ z, AnalyticAt ℝ R z)
    (hr' : ∀ t, R (e,t) = d + t • v) :
    ∃ (g : ι → Data A E → ℝ[X]) (δ : ℝ), 0 < δ ∧ (∀ i, Sturm.Family (g i)) ∧
      ∀ z ∈ ball ((a,e),0) δ, ∀ y ∈ Icc (-δ) δ, rebuild R z y ∈ U ∧
        (0 < z.2 → ∀ i, SignType.sign (f i (rebuild R z y)) =
          SignType.sign ((g i (z-((a,e),0))).eval y)) := by
  let b : Data A E := ((a,e),0)
  let L := shifted R b
  have ht (t : ℝ) : L (0,t) = ((a,d+t • v),0) := by simp [L,shifted,rebuild,b,hr']
  have h₀ : L 0 = ((a,d),0) := by simpa [Prod.zero_eq_mk] using ht 0
  have hl : AnalyticAt ℝ L 0 := analytic_shifted hr b
  have hl' : Tendsto L (𝓝 0) (𝓝 ((a,d),0)) := h₀ ▸ (show ContinuousAt L 0 from hl.continuousAt).tendsto
  choose F hF hF' hF'' using h
  have hh (i : ι) : (∀ᶠ w in 𝓝 (0:Data A E × ℝ), (F i ∘ L) w = 0) ∨
      ¬∀ᶠ t in 𝓝 (0:ℝ), (F i ∘ L) (0,t) = 0 := by
    rcases hF' i with hz|hz
    · exact Or.inl (hl'.eventually hz)
    exact Or.inr (by simpa only [Function.comp_apply,ht] using hz)
  choose g hg _ he using fun i => Sturm.prepare_sign ((hF i).comp_of_eq hl h₀) (hh i)
  have hs := hl'.eventually (eventually_mem_set.mpr hU)
  obtain ⟨r,hr₀,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hs.and
    ((hl'.eventually (eventually_all.mpr hF'')).and (eventually_all.mpr he)))
  refine ⟨g,r/2,by positivity,hg,?_⟩
  intro z hz y hy
  have hzr : ‖z-b‖ < r/2 := by simpa only [mem_ball,dist_eq_norm,b] using hz
  have hyr : ‖y‖ ≤ r/2 := by rw [Real.norm_eq_abs]; exact abs_le.mpr hy
  have hw : (z-b,y) ∈ ball (0 : Data A E × ℝ) r := by
    rw [mem_ball,dist_zero_right,Prod.norm_mk,max_lt_iff]
    constructor <;> linarith
  have heq : L (z-b,y) = rebuild R z y := by simp [L,shifted]
  obtain ⟨hu,h₁,h₂⟩ := hb _ hw
  simp only [Function.comp_apply,heq] at hu h₁ h₂
  exact ⟨hu,fun ht i => (h₁ i ht).trans (h₂ i)⟩

end Param
end STLC3
