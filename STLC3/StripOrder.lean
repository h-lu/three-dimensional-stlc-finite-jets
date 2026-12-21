/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleOrderAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ × ℝ → E} {k n : ℕ} {M : Value tiny} {u : ℝ → ℝ} {v : ℝ}

lemma strip_divide (h : AnalyticAt ℝ f (0,v)) :
    ∃ g : ℝ × ℝ → E, AnalyticAt ℝ g (0,v) ∧ ∀ᶠ p in 𝓝 (0,v),
      f p - f (0,p.2) = p.1 • g p := by
  let a (z : ℝ × ℝ) := (z.1,z.2+v)
  let b (z : ℝ × ℝ) := (z.1,z.2-v)
  have ha : AnalyticAt ℝ a 0 := (analytic_fst _).prod ((analytic_snd _).add analyticAt_const)
  have hb : AnalyticAt ℝ b (0,v) := (analytic_fst _).prod ((analytic_snd _).sub analyticAt_const)
  have hf : AnalyticAt ℝ (fun z => f (a z)-f (0,z.2+v)) 0 :=
    (show AnalyticAt ℝ f (a 0) by simpa [a] using h).comp ha |>.sub
      ((show AnalyticAt ℝ f (0,(0:ℝ × ℝ).2+v) by simpa using h).comp
        (f := fun z : ℝ × ℝ => (0,z.2+v)) (x := 0) (analyticAt_const.prod ((analytic_snd _).add analyticAt_const)))
  obtain ⟨g,hg,_,he⟩ := Division.first hf (Eventually.of_forall fun t => sub_self _)
  have hz : b (0,v) = 0 := by simp [b]
  refine ⟨g ∘ b,(show AnalyticAt ℝ g (b (0,v)) by rwa [hz]).comp hb,?_⟩
  have ht : Tendsto b (𝓝 (0,v)) (𝓝 0) := hz ▸ hb.continuousAt.tendsto
  filter_upwards [ht.eventually he] with p hp
  simpa [Function.comp_def,a,b] using hp

omit [CompleteSpace E] in
lemma strip_slice (h : AnalyticAt ℝ f (0,v)) : AnalyticAt ℝ (fun s => f (s,v)) 0 :=
  h.comp (f := fun s : ℝ => (s,v)) (x := 0) (analyticAt_id.prod analyticAt_const)

lemma strip_power_at (h : AnalyticAt ℝ f (0,v))
    (h₀ : ∀ᶠ w in 𝓝 v, w ∈ Icc (0:ℝ) 1 → mag tiny (fun s => f (s,w)) ≲ₐ grain^k)
    (hu : ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1)
    (ht : Tendsto u (tiny : Filter ℝ) (𝓝 v)) :
    mag tiny (fun s => f (s,u s)) ≲ₐ grain^k := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero]
    exact mag_limit (h.continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht))
  | succ k ih =>
    have hh : ∀ᶠ w in 𝓝 v, w ∈ Icc (0:ℝ) 1 → f (0,w) = 0 := by
      filter_upwards [h₀,(show Tendsto (fun w => (0,w)) (𝓝 v) (𝓝 ((0:ℝ),v)) from
        tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        h.eventually_analyticAt] with w hw ha he
      obtain ⟨x,hx⟩ := (grain_order (strip_slice ha)).mp (hw he)
      exact hx.at_zero (Nat.succ_pos k)
    obtain ⟨g,hg,he⟩ := strip_divide h
    have hc : ∀ᶠ w in 𝓝 v, ∀ᶠ s in 𝓝 (0:ℝ), f (s,w)-f (0,w) = s • g (s,w) := by
      have he' := he
      rw [nhds_prod_eq] at he'
      obtain ⟨I,hI,J,hJ,hsub⟩ := mem_prod_iff.mp he'
      exact (eventually_mem_set.mpr hJ).mono fun w hw =>
        (eventually_mem_set.mpr hI).mono fun s hs => @hsub (s,w) ⟨hs,hw⟩
    have hd : ∀ᶠ w in 𝓝 v, w ∈ Icc (0:ℝ) 1 → mag tiny (fun s => g (s,w)) ≲ₐ grain^k := by
      filter_upwards [h₀,hh,hc] with w hw hz hc hw'
      have ha := hw hw'
      have hq : (fun s => f (s,w)) =ᶠ[tiny] (fun s => s • g (s,w)) := by
        filter_upwards [tiny_limit.eventually hc] with s hs
        simpa only [id_eq,hz hw',sub_zero] using hs
      rw [mag_eq hq,mag_smul,show along tiny (fun s => s) = grain from rfl,abs_of_pos grain_pos,
        mul_comm,pow_succ] at ha
      exact ha.cancel grain_pos.ne'
    have hq : (fun s => f (s,u s)) =ᶠ[tiny] (fun s => s • g (s,u s)) := by
      filter_upwards [hu,ht.eventually hh,(tiny_limit.prodMk_nhds ht).eventually he]
        with s hs hz ha
      simpa only [id_eq,hz hs,sub_zero] using ha
    rw [mag_eq hq,mag_smul,show along tiny (fun s => s) = grain from rfl,
      abs_of_pos grain_pos,pow_succ']
    exact (ih hg hd).mul_left _

end Scale
end STLC3
