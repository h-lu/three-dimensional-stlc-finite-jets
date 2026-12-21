/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AfterColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K) (j : Fin n)

open Visit

def suffix (s : ℝ) (r : ℕ) : Field := fun x => endpoint i X x (last r (f.dur s))

lemma suffix_limit (r : ℕ) :
    Tendsto (fun z : ℝ × State => (last r (f.dur z.1), z.2)) (𝓝 0) (𝓝 0) := by
  have ha := ((last_analytic r _).comp (f.dur_analytic.comp
    (f := Prod.fst) (x := (0 : ℝ × State)) (analytic_fst _))).prod (analytic_snd _)
  simpa only [Function.comp_apply,Prod.fst_zero,Prod.snd_zero,dur_zero,last_zero,
    Prod.zero_eq_mk] using ha.continuousAt.tendsto

lemma suffix_relates :
    ∀ᶠ z in 𝓝 (0:ℝ × State), Relates (f.suffix z.1 (j.val+1)) z.2
      (X.vertex (i j)) (f.terminal z.1 j) := by
  have ht := f.suffix_limit (j.val+1)
  filter_upwards [ht.eventually (flow_analytic i X).eventually_analyticAt,
    ht.eventually (push_flow i X (X.vertex (i j))).eventually_nhds] with z ha he
  refine ⟨ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  have hh : Tendsto (fun x : State => (last (j.val+1) (f.dur z.1),x))
      (𝓝 z.2) (𝓝 (last (j.val+1) (f.dur z.1),z.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hh.eventually he).mono fun _ h => h.2

lemma suffix_step :
    ∀ᶠ z in 𝓝 (0:ℝ × State), f.suffix z.1 j.val z.2 =
      f.suffix z.1 (j.val+1) (X.evolve (corner_cube (i j)) (f.dur z.1 j) z.2) := by
  have h₁ (t : Times n) : first j.val (last j.val t) = 0 := by
    ext k
    simp only [first,last,Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  have h₂ (t : Times n) : last (j.val+1) (last j.val t) = last (j.val+1) t := by
    ext k
    simp only [last]
    split_ifs <;> first | rfl | omega
  have ht := f.suffix_limit j.val
  filter_upwards [ht.eventually (split_at i X j),
    (continuousAt_snd (p := (0 : ℝ × State))).tendsto.eventually (flow_id i X)]
    with z hs hi
  simpa only [suffix,flow,cutState,headState,h₁,hi,h₂,show ∀ t : Times n, last j.val t j = t j
    from fun t => by simp [last]] using hs

lemma suffix_end :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.suffix s (j.val+1) ((after f j).q s) = f.stop s := by
  filter_upwards [(after f j).down_eq] with s hs
  rw [after_post] at hs
  exact hs

lemma suffix_part :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ h : f.moving.Regular i X (f.center s),
      (f.extended s h).D ((f.extended s h).part j) =
        fderiv ℝ (f.suffix s (j.val+1)) ((after f j).q s) (radial (after f j).q s) := by
  have ht := (f.suffix_limit (j.val+1)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))) |>.prodMk_nhds
      (after f j).q_limit)
  filter_upwards [after_part f j,(after f j).transport_vector,
    ht.eventually (flow_analytic i X).eventually_analyticAt] with s hp he ha h
  have hb : radial (after f j).base s = s := by
    change radial (fun r : ℝ => r) s = _
    simp [radial]
  rw [hb,after_post] at he
  rw [hp h]
  exact he.symm.trans (SecondOrder.slice_eq ha _).symm


lemma suffix_covector :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ v, f.covector s
        (fderiv ℝ (f.suffix s (j.val+1)) ((after f j).q s) v) = (after f j).p s v := by
  have ht := (f.suffix_limit (j.val+1)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))) |>.prodMk_nhds
      (after f j).q_limit)
  filter_upwards [ht.eventually (flow_analytic i X).eventually_analyticAt] with s ha v
  rw [Visit.p_apply,after_post]
  exact congrArg (f.covector s) (SecondOrder.slice_eq ha v)

lemma suffix_column {Z : Field} (hZ : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), fderiv ℝ (f.suffix s (j.val+1)) ((after f j).q s)
      (Z ((after f j).q s)) =
      (after f j).p s (Z ((after f j).q s)) • f.columnK (f.normalizeMoving Z) s j := by
  have ht := (f.suffix_limit (j.val+1)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))) |>.prodMk_nhds
      (after f j).q_limit)
  have hb := analytic_eval (after f j).p_analytic
    (hZ.comp_of_eq (after f j).q_analytic (after f j).q_zero)
  have h₀ : (after f j).p 0 (Z ((after f j).q 0)) ≠ 0 := by
    rw [Visit.q_zero,Visit.p_zero]; exact hn
  filter_upwards [ht.eventually (push_flow i X Z),f.suffix_end j,f.suffix_covector j,
    (hb.continuousAt.eventually_ne h₀).filter_mono nhdsWithin_le_nhds] with s hh he hc hp
  have hw : fderiv ℝ (f.suffix s (j.val+1)) ((after f j).q s) (Z ((after f j).q s)) =
      f.movingImage Z (s,last (j.val+1) (f.dur s)) := by
    unfold movingImage
    rw [← he]
    exact hh.2
  rw [← hc,hw]
  change _ = _ • ((_ : ℝ)⁻¹ • _)
  rw [smul_inv_smul₀]
  rwa [← hw,hc]

end Hierarchy.Family
end STLC3
