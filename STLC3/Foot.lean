/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalWitness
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

namespace Transit
variable (D : Transit X L i)

/-- Projection onto the section along the normalized i-flow. -/
def foot (p : State) := D.flow (p,-L p)

@[simp] lemma foot_zero : D.foot 0 = 0 := by
  rw [foot,map_zero,neg_zero]; exact D.origin

lemma foot_regular : AnalyticAt ℝ D.foot 0 :=
  D.analytic_flow.comp_of_eq (analyticAt_id.prod (L.analyticAt _).fun_neg)
    (by ext <;> simp)

lemma foot_limit : Tendsto D.foot (𝓝 0) (𝓝 0) := by
  simpa using D.foot_regular.continuousAt.tendsto

lemma foot_param : Tendsto (fun p : State => (p,-L p)) (𝓝 0) (𝓝 0) :=
  tendsto_id.prodMk_nhds (by simpa using (L.continuous.tendsto 0).neg)

lemma foot_section : ∀ᶠ p in 𝓝 0, L (D.foot p) = 0 := by
  filter_upwards [(foot_param (L := L)).eventually D.shift] with p hp
  simpa [foot] using hp

lemma retrieve : ∀ᶠ p in 𝓝 0, D.flow (D.foot p,L p) = p := by
  filter_upwards [(foot_param (L := L)).eventually D.inverse] with p hp
  simpa [foot] using hp

lemma foot_fixed : ∀ᶠ p in 𝓝 0, L p = 0 → D.foot p = p := by
  filter_upwards [D.flow_zero] with p hp he
  rwa [foot,he,neg_zero]

lemma foot_const : ∀ᶠ z in 𝓝 (0:Param), D.foot (D.flow z) = D.foot z.1 := by
  have ht : Tendsto (fun z : Param => (z,-L (D.flow z))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa using ((L.continuous.tendsto 0).comp D.tends).neg)
  filter_upwards [ht.eventually D.add,D.shift] with z he hh
  change D.flow (z.1,z.2 + -L (D.flow z)) = D.foot (D.flow z) at he
  rw [← he,hh,show z.2 + -(L z.1 + z.2) = -L z.1 by ring,foot]

lemma along_from : ∀ᶠ z in 𝓝 (0:Param),
    D.flow (D.foot z.1,z.2) = D.flow (z.1,z.2-L z.1) := by
  have ht : Tendsto (fun z : Param => ((z.1,-L z.1),z.2)) (𝓝 0) (𝓝 0) :=
    ((foot_param (L := L)).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  filter_upwards [ht.eventually D.add] with z he
  simpa only [neg_add_eq_sub,foot] using he.symm

lemma foot_deriv (hv : L v = 0) : fderiv ℝ D.foot 0 v = v := by
  have ht : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hh := D.foot_regular.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (zero_smul ..).symm
  apply hh.unique
  apply ht.congr_of_eventuallyEq
  have he : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by simpa using ht.continuousAt.tendsto
  filter_upwards [he.eventually D.foot_fixed] with s hs
  exact hs (by simp [hv])

lemma foot_orbit : ∀ᶠ s in 𝓝 (0:ℝ), D.foot (D.orbit.q s) = 0 := by
  filter_upwards [axis_limit.eventually D.foot_const] with s he
  exact he.trans D.foot_zero

lemma foot_lead (W : Transit X L j) (hv : L v = 0)
    (hh : Leading k (fun s => W.orbit.q s - D.orbit.q s) v) :
    Leading k (fun s => D.foot (W.orbit.q s)) v := by
  have he := hh.difference D.foot_regular W.orbit.q_analytic D.orbit.q_analytic
    W.orbit.q_zero D.orbit.q_zero
  rw [D.foot_deriv hv] at he
  exact he.congr (D.foot_orbit.mono fun _ h => by simp only [h,sub_zero])

end Transit

end Cut
end System
end STLC3
