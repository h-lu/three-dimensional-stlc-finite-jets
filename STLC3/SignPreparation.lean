/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootBranch

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial Companion

lemma stable_sign {A : Type*} {l : Filter A} {f : A → ℝ} {v : ℝ}
    (hf : Tendsto f l (𝓝 v)) (hv : v ≠ 0) :
    ∀ᶠ i in l, SignType.sign (f i) = SignType.sign v := by
  rcases lt_or_gt_of_ne hv with hn|hp
  · exact (hf.eventually_lt_const hn).mono (fun i hi => (sign_neg hi).trans (sign_neg hn).symm)
  · exact (hf.eventually_const_lt hp).mono (fun i hi => (sign_pos hi).trans (sign_pos hp).symm)

theorem stable_positive : Stable (𝓝[>] (0:ℝ)) := by
  intro f hf
  by_cases hz : ∀ᶠ t in 𝓝 (0:ℝ), f t = 0
  · exact ⟨0,(hz.filter_mono nhdsWithin_le_nhds).mono (fun t ht => sign_eq_zero_iff.mpr ht)⟩
  obtain ⟨k,v,hv,g,hg,rfl,he⟩ := Leading.exists_of_nonzero hf hz
  refine ⟨SignType.sign (g 0),?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (stable_sign hg.continuousAt.tendsto hv).filter_mono nhdsWithin_le_nhds] with t ht ht' he'
  rw [ht',smul_eq_mul,sign_mul,sign_pos (pow_pos (show 0 < t from ht) _),one_mul,he']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Away from zero on the last axis the signs equate to the signs on
the entire corresponding half-axis. Only used for prepared polynomials. -/
def AxisSigns (p : E → ℝ[X]) :=
  ∀ a : ℝ, a ≠ 0 → ∀ᶠ z in 𝓝 ((0:E),a), ∀ t : ℝ, 0 < t →
    SignType.sign ((p z.1).eval z.2) = SignType.sign ((p 0).eval (t*a))

lemma Family.axis {p : E → ℝ[X]} (hp : Family p) {d : ℕ} {b : ℝ}
    (hb : b ≠ 0) (he : ∀ a, (p 0).eval a = b*a^d) : AxisSigns p := by
  intro a ha
  let f := fun z : E × ℝ => (p z.1).eval z.2
  have hf : ContinuousAt f ((0:E),a) := by
    have h := (hp.compose (u := Prod.fst) (analytic_fst (0:E × ℝ)) rfl).evaluation
      ((analytic_snd _).fun_add (analyticAt_const (v := a)))
    let w := fun z : E × ℝ => (z.1,z.2-a)
    have hw : Tendsto w (𝓝 ((0:E),a)) (𝓝 0) := by
      simpa [w,Prod.zero_eq_mk] using
        (show ContinuousAt w ((0:E),a) by unfold w; fun_prop).tendsto
    have hh := h.continuousAt.tendsto.comp hw
    simpa [ContinuousAt,f,w,Function.comp_def] using hh
  have hn : f (0,a) ≠ 0 := by
    change (p 0).eval a ≠ 0
    rw [he]
    exact mul_ne_zero hb (pow_ne_zero _ ha)
  filter_upwards [stable_sign hf.tendsto hn] with z hz
  intro t ht
  change SignType.sign (f z) = _
  rw [hz,show f (0,a) = _ from he a,he,sign_mul,sign_mul,sign_pow,sign_pow,sign_mul,
    sign_pos ht,one_mul]

theorem prepare_sign [CompleteSpace E] {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h : (∀ᶠ z in 𝓝 0, f z = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 0) :
    ∃ p : E → ℝ[X], Family p ∧ AxisSigns p ∧
      ∀ᶠ z in 𝓝 (0:E × ℝ), SignType.sign (f z) = SignType.sign ((p z.1).eval z.2) := by
  rcases h with h|h
  · refine ⟨_, Family.const 0, fun _ _ => Eventually.of_forall (fun _ _ _ => by simp), ?_⟩
    exact h.mono (fun z hz => by simp [hz])
  obtain ⟨d,c,U,hc,hc₀,hU,hU₀,he⟩ := weierstrass hf h
  let p := fun x => C (U 0) * monicPoly (c x)
  have hp : Family p := (Family.const _).mul (Family.of_coeff hc)
  refine ⟨p,hp,hp.axis (d := d) hU₀ (fun a => ?_),?_⟩
  · simp [p,monic_eval,hc₀,poly]
  filter_upwards [he,stable_sign hU.continuousAt.tendsto hU₀] with z hz hu
  simp only [hz,p,eval_mul,eval_C,monic_eval,sign_mul,hu]

end Sturm
end STLC3
