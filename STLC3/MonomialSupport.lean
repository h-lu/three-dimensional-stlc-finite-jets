/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : (ℝ × ℝ) → ℝ} {Ξ : Finset Power}

namespace Monom


def support (f : (ℝ × ℝ) → ℝ) := {a : ℕ × ℕ | Taylor.cell f a.1 a.2 ≠ 0}

lemma line_zero (hf : AnalyticAt ℝ f 0) (he : ¬ (support f).Nonempty) (p : (ℝ × ℝ)) :
    ∀ᶠ s in 𝓝 (0:ℝ), f (s • p) = 0 := by
  by_contra hn
  have ha : AnalyticAt ℝ (fun s : ℝ => s • p) 0 := analyticAt_id.smul analyticAt_const
  obtain ⟨k,c,hc,hk⟩ := Leading.exists_of_nonzero
    (hf.comp_of_eq ha (zero_smul ℝ p)) hn
  let w : PlaneWeight := ⟨1,1,one_pos,le_rfl⟩
  have hh : w.Allows 0 (k+1) f := fun i j hij => (he ⟨(i,j),hij⟩).elim
  obtain ⟨_,G,_,hg⟩ := PlaneWeight.expand hf hh
  have hg' : AnalyticAt ℝ (fun s => G (s,p)) 0 :=
    (hg.analytic p).comp (f := fun s => (s,p)) (analyticAt_id.prod analyticAt_const)
  have hl : Leading (k+1) (fun s : ℝ => f (s • p)) (G (0,p)) := by
    refine ⟨_,hg',rfl,?_⟩
    have ht : Tendsto (fun s => (s,p)) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ),p)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hg.local_eq p)] with s hs
    simpa only [PlaneWeight.stretch,w,pow_one,pow_zero,one_mul,Prod.smul_mk,smul_eq_mul]
      using! hs.symm
  exact (grain_later (Nat.lt_succ_self k)).not_ge (pow_ne_zero _ grain_pos.ne')
    ((mag_lower hk hc).trans (mag_scale hl))

lemma flat (hf : AnalyticAt ℝ f 0) (he : ¬ (support f).Nonempty) :
    f =ᶠ[𝓝 0] 0 := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0:(ℝ × ℝ)) hε] with p hp
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (t • p)) (Icc (0:ℝ) 1) := by
    intro t ht
    have hs : dist (t • p) 0 < ε := by
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa using hp)
    exact (hb hs).comp (f := fun t : ℝ => t • p) (analyticAt_id.smul analyticAt_const)
  have ht := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (line_zero hf he p) (right_mem_Icc.mpr zero_le_one)
  simpa using ht

end Monom
end FastSector

end STLC3
