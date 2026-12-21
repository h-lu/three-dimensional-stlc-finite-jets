/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlanHead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Visit

lemma entry_cut (f : Family B D F i X univ K) (j : Fin n) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ d, Plan.atCut X (f.covector s) (f.start s)
      ((f.priced s).take j.val) ((f.priced s).drop j.val) d =
      (f.segment j).p (s,0) (X.vertex d ((f.segment j).q (s,0))) := by
  have ht := (f.dur_analytic.prod f.start_analytic).continuousAt.tendsto
  rw [f.dur_zero,f.start_zero,← Prod.zero_eq_mk] at ht
  have hp := (f.entry_analytic j).continuousAt.tendsto
  rw [f.entry_zero] at hp
  have ha := (((last_analytic j.val _).comp f.dur_analytic).prod
    (f.entry_analytic j)).continuousAt.tendsto
  simp only [Function.comp_apply,f.dur_zero,last_zero,f.entry_zero,← Prod.zero_eq_mk] at ha
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ht.eventually (take_head i X j),
    hp.eventually (drop_tail i X j).eventually_nhds,
    ha.eventually (flow_analytic i X).eventually_analyticAt] with s hq he hd d
  let G := fun x : State => (last j.val (f.dur s),x)
  have hG : HasFDerivAt G (ContinuousLinearMap.inr ℝ (Times n) State) (f.entry j s) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hg := hd.differentiableAt.hasFDerivAt.comp (f := G) _ hG
  have hg' : (flow i X ∘ G) =ᶠ[𝓝 (f.entry j s)] Plan.finish ((f.priced s).drop j.val) X :=
    he.mono fun _ hu => (hu _ _).symm
  have h₁ : f.strip j (s,0) = f.entry j s := by simp [strip,spent,entry,headState]
  have h₂ : f.rest j (s,0) = last j.val (f.dur s) := by
    ext y
    simp only [rest,spent,zero_smul,add_zero,Pi.sub_apply,Times.first,Times.last]
    split_ifs <;> first | omega | simp
  have hh : Plan.finish ((f.priced s).take j.val) X (f.start s) = f.entry j s := hq _
  rw [Plan.atCut,hh,Plan.pull,← hg'.fderiv_eq,hg.fderiv]
  simp only [segment,elapsed,zero_mul,stripDual,stripData,h₁,h₂]
end Hierarchy.Family

end STLC3
