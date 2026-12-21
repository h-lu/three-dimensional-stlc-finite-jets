/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}


lemma down_time {Q : Transit.Param → Prop} (h : ∀ᶠ z in 𝓝 0, Q z) :
    ∀ᶠ z in 𝓝 (0:Transit.Param), ∀ s ∈ Icc 0 z.2, Q (z.1,s) := by
  obtain ⟨δ,hδ,he⟩ := eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds 0 hδ] with z hz s hs
  apply he
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] at hz ⊢
  exact (max_le_max le_rfl (by
    rw [abs_of_nonneg hs.1,abs_of_nonneg (hs.1.trans hs.2)]; exact hs.2)).trans_lt hz

def leg (X : System m) (i : Label m) (z : Transit.Param) := X.evolve (corner_cube i) z.2 z.1

lemma leg_analytic (X : System m) (i : Label m) : AnalyticAt ℝ (leg X i) 0 :=
  X.evolve_comp_analytic _ (analytic_snd _) (analytic_fst _) rfl rfl

@[simp] lemma leg_zero (X : System m) (i : Label m) : leg X i 0 = 0 := by
  simp [leg]

lemma leg_limit (X : System m) (i : Label m) :
    Tendsto (leg X i) (𝓝 0) (𝓝 0) := by
  simpa using (leg_analytic X i).continuousAt.tendsto

lemma leg_continuous (X : System m) (i : Label m) (L : Axis) :
    ∀ᶠ z in 𝓝 (0:Transit.Param), ContinuousOn (fun t => L (leg X i (z.1,t))) (Icc 0 z.2) := by
  filter_upwards [down_time (leg_analytic X i).eventually_analyticAt] with z hz t ht
  exact ((L.continuous.continuousAt.comp (hz _ ht).continuousAt).comp
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

namespace Transit
variable (D : Transit X L i)

lemma hits :
    ∀ᶠ z in 𝓝 (0:Transit.Param), D.flow (z.1,L (leg X i z) - L z.1) = leg X i z := by
  filter_upwards [D.recover] with z hz
  unfold flow
  simp only [leg,hz]

lemma displacement : Tendsto (fun z : Transit.Param => (z.1,L (leg X i z) - L z.1))
    (𝓝 0) (𝓝 0) := by
  have ht := L.continuous.tendsto 0
  rw [map_zero] at ht
  exact continuousAt_fst.tendsto.prodMk_nhds (by
    simpa only [sub_zero] using! (ht.comp (leg_limit X i)).sub (ht.comp (continuousAt_fst (p := (0:Transit.Param))).tendsto))

lemma foot_invariant :
    ∀ᶠ z in 𝓝 (0:Transit.Param), D.foot (leg X i z) = D.foot z.1 := by
  filter_upwards [(displacement (L := L) (X := X) (i := i)).eventually D.foot_const,D.hits]
    with z he hh
  rw [hh] at he
  exact he

lemma foot_leg :
    ∀ᶠ z in 𝓝 (0:Transit.Param), D.flow (D.foot z.1,L (leg X i z)) = leg X i z := by
  filter_upwards [D.foot_invariant,(leg_limit X i).eventually D.retrieve] with z hh he
  rwa [hh] at he

lemma cover :
    ∀ᶠ z in 𝓝 (0:Transit.Param), 0 ≤ z.2 →
      ∀ x ∈ uIcc (L z.1) (L (leg X i z)),
        ∃ s ∈ Icc 0 z.2, D.flow (D.foot z.1,x) = leg X i (z.1,s) := by
  filter_upwards [down_time D.foot_leg,leg_continuous X i L,
    (continuousAt_fst (p := (0:Transit.Param))).tendsto.eventually X.evolve_zero_time] with z he hc hz ht x hx
  have h : ContinuousOn (fun s => L (leg X i (z.1,s))) (uIcc 0 z.2) := by
    rwa [uIcc_of_le ht]
  have hh := intermediate_value_uIcc h
  simp only [uIcc_of_le ht,leg,hz (corner_cube i)] at hh
  obtain ⟨s,hs,rfl⟩ := hh hx
  exact ⟨s,hs,he s hs⟩

include D in
lemma speed_limit :
    ∃ g : Transit.Param → ℝ, Tendsto g (𝓝 0) (𝓝 ((X.speed L i)⁻¹)) ∧
      ∀ᶠ z in 𝓝 0, z.2 = (L (leg X i z) - L z.1) * g z := by
  obtain ⟨c,ha,hc,he⟩ := D.time_factor
  have ht := displacement (L := L) (X := X) (i := i)
  refine ⟨_,hc ▸ ha.continuousAt.tendsto.comp ht,?_⟩
  filter_upwards [ht.eventually he,D.recover] with z hh hr
  exact hr.symm.trans hh

end Transit

end Cut
end System
end STLC3
