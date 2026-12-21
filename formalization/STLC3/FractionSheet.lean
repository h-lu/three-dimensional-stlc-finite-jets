/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameNeighborhood
public import STLC3.SheetAlong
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

open Transport


def elapsed (z : Domain) : Domain := (z.1,z.2*f.dur z.1 j)

def segment : Sheet where
  q z := f.strip j (f.elapsed j z)
  p z := f.stripDual j (f.elapsed j z)
  τ s := f.dur s j

lemma elapsed_zero (u : ℝ) : f.elapsed j (0,u) = 0 := by
  simp [elapsed,f.dur_zero,Prod.zero_eq_mk]

lemma elapsed_analytic (u : ℝ) : AnalyticAt ℝ (f.elapsed j) (0,u) :=
  (analytic_fst _).prod ((analytic_snd _).fun_mul
    ((component f.dur_analytic j).comp_of_eq (analytic_fst _) rfl))

lemma segment_state (u : ℝ) : AnalyticAt ℝ (f.segment j).q (0,u) :=
  (f.strip_analytic j).comp_of_eq (f.elapsed_analytic j u) (f.elapsed_zero j u)

lemma segment_dual (u : ℝ) : AnalyticAt ℝ (f.segment j).p (0,u) :=
  (f.dual_analytic j).comp_of_eq (f.elapsed_analytic j u) (f.elapsed_zero j u)

lemma segment_zero (u : ℝ) : (f.segment j).q (0,u) = 0 := by
  simp only [segment,f.elapsed_zero,f.strip_zero]

lemma segment_initial (u : ℝ) : (f.segment j).p (0,u) = f.covector 0 := by
  simp only [segment,f.elapsed_zero,f.dual_zero]

lemma fraction_deriv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : Domain} {g : Domain → G} {v : G}
    (ha : AnalyticAt ℝ (fun y => g (f.elapsed j y)) z)
    (hd : HasDerivAt (fun t => g (z.1,t)) v (z.2*f.dur z.1 j)) :
    fderiv ℝ (fun y => g (f.elapsed j y)) z (0,1) = f.dur z.1 j • v := by
  have hh := hd.scomp z.2 ((hasDerivAt_id' z.2).mul_const (f.dur z.1 j))
  rw [one_mul] at hh
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _)) rfl).unique hh

lemma fraction_equations (u : ℝ) :
    ∀ᶠ z in 𝓝 ((0,u):Domain),
      fderiv ℝ (f.segment j).q z (0,1) =
        f.dur z.1 j • (f.segment j).velocity (X.vertex (i j)) z ∧
      fderiv ℝ (f.segment j).p z (0,1) =
        f.dur z.1 j • (f.segment j).adjoint (X.vertex (i j)) z := by
  have ht := (f.elapsed_analytic j u).continuousAt.tendsto
  rw [f.elapsed_zero] at ht
  filter_upwards [(f.segment_state j u).eventually_analyticAt,
    (f.segment_dual j u).eventually_analyticAt,ht.eventually (f.strip_velocity j),
    ht.eventually (f.adjoint_eq j)] with z ha hb hq hp
  exact ⟨f.fraction_deriv j (g := f.strip j) ha hq,
    f.fraction_deriv j (g := f.stripDual j) hb hp⟩

theorem segment_solves (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, (f.segment j).Solves (X.vertex (i j)) (s,u) := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, f.dur s j ≠ 0 →
      (f.segment j).Solves (X.vertex (i j)) (s,u) := by
    apply Tame.tube (P := fun z => f.dur z.1 j ≠ 0 →
      (f.segment j).Solves (X.vertex (i j)) z) isCompact_Icc
    intro u _
    have ht := (f.segment_state j u).continuousAt.tendsto
    rw [f.segment_zero] at ht
    filter_upwards [(f.fraction_equations j u).eventually_nhds,
      (f.segment_state j u).eventually_analyticAt,(f.segment_dual j u).eventually_analyticAt,
      ht.eventually (X.velocity_analytic (corner (i j))).eventually_analyticAt,
      continuousAt_fst.tendsto.eventually (component f.dur_analytic j).eventually_analyticAt]
      with z h₁ h₂ h₃ h₄ h₅ hz
    exact ⟨h₄,h₂,h₃,h₅,hz,h₁.mono fun _ h => h.1,h₁.mono fun _ h => h.2⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,f.live_pos hj] with s hs hd u hu
  exact hs u hu hd.ne'

end Hierarchy.Family
end STLC3
