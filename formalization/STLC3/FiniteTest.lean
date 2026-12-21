/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CurveSelection

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Sturm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma analytic_sqnorm {f : E → H} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => ‖f y‖^2) x := by
  simp only [← real_inner_self_eq_norm_sq]
  exact analytic_eval (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).analyticAt _).comp hf) hf

/-- Along each ultrafilter a finite conjunction of analytic signs decides
the truth value locally. -/
def FiniteTest (P : E → Prop) :=
  ∀ u : Ultrafilter E, Fixed (tests u ⊓ 𝓝 0) P

namespace FiniteTest

variable {P Q : E → Prop} {f g : E → ℝ}

theorem arc [FiniteDimensional ℝ E] (h : FiniteTest P) (he : ∃ᶠ x in 𝓝 0, P x) :
    ArcThrough P := by
  obtain ⟨u,hu,hp⟩ := ultra he
  have hx := (h u).holds (le_inf (le_tests u) hu) hp
  obtain ⟨s,hs,t,ht,hst⟩ := eventually_inf.mp hx
  exact ((selects E).of_tests (P := fun x => x ∈ s) hu hs).imp
    ((eventually_mem_set.mpr ht).mono (fun x hx h => hst x ⟨h,hx⟩))

lemma congr (h : FiniteTest P) (he : ∀ᶠ x in 𝓝 0, P x ↔ Q x) : FiniteTest Q :=
  fun u => (h u).congr ((he.filter_mono inf_le_right).mono (fun _ hx => propext hx))

lemma and (h : FiniteTest P) (h' : FiniteTest Q) : FiniteTest (fun x => P x ∧ Q x) :=
  fun u => (h u).map₂ (h' u) And

lemma or (h : FiniteTest P) (h' : FiniteTest Q) : FiniteTest (fun x => P x ∨ Q x) :=
  fun u => (h u).map₂ (h' u) Or

lemma neg (h : FiniteTest P) : FiniteTest (fun x => ¬P x) :=
  fun u => (h u).map Not

lemma all {ι : Type*} [Finite ι] {R : ι → E → Prop} (h : ∀ i, FiniteTest (R i)) :
    FiniteTest (fun x => ∀ i, R i x) := by
  intro u
  choose b hb using fun i => h i u
  refine ⟨∀ i, b i,?_⟩
  filter_upwards [eventually_all.mpr hb] with x hx
  exact propext (forall_congr' (fun i => (hx i).to_iff))

lemma const (b : Prop) : FiniteTest (fun _ : E => b) := fun _ => Fixed.const _ _

lemma sign (hf : AnalyticAt ℝ f 0) (b : SignType) :
    FiniteTest (fun x => SignType.sign (f x) = b) := by
  intro u
  obtain ⟨s,hs⟩ := tests_stable u _ hf
  exact ⟨s = b,(hs.filter_mono inf_le_left).mono (fun _ he => congrArg (· = b) he)⟩

lemma lt (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    FiniteTest (fun x => f x < g x) :=
  (sign (hg.fun_sub hf) 1).congr (Eventually.of_forall (fun _ =>
    sign_eq_one_iff.trans sub_pos))

lemma le (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    FiniteTest (fun x => f x ≤ g x) :=
  (lt hg hf).neg.congr (Eventually.of_forall (fun _ => not_lt))

lemma eq (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    FiniteTest (fun x => f x = g x) :=
  (sign (hf.fun_sub hg) 0).congr (Eventually.of_forall (fun _ =>
    sign_eq_zero_iff.trans sub_eq_zero))

lemma norm_lt {a : E → H} (ha : AnalyticAt ℝ a 0) (hf : AnalyticAt ℝ f 0) :
    FiniteTest (fun x => ‖a x‖ < f x) := by
  apply ((lt (analyticAt_const (v := 0)) hf).and
    (lt (analytic_sqnorm ha) (hf.fun_pow 2))).congr
  exact Eventually.of_forall (fun x => ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp h.2,
    fun h => ⟨(norm_nonneg _).trans_lt h,(sq_lt_sq₀ (norm_nonneg _)
      ((norm_nonneg _).trans h.le)).mpr h⟩⟩)

lemma norm_le {a : E → H} (ha : AnalyticAt ℝ a 0) (hf : AnalyticAt ℝ f 0) :
    FiniteTest (fun x => ‖a x‖ ≤ f x) := by
  apply ((le (analyticAt_const (v := 0)) hf).and
    (le (analytic_sqnorm ha) (hf.fun_pow 2))).congr
  exact Eventually.of_forall (fun x => ⟨fun h => (sq_le_sq₀ (norm_nonneg _) h.1).mp h.2,
    fun h => ⟨(norm_nonneg _).trans h,(sq_le_sq₀ (norm_nonneg _)
      ((norm_nonneg _).trans h)).mpr h⟩⟩)

lemma vector_eq {a b : E → H} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) :
    FiniteTest (fun x => a x = b x) := by
  simpa [sub_eq_zero] using norm_le (ha.fun_sub hb) (analyticAt_const (v := 0))

end FiniteTest
end STLC3
