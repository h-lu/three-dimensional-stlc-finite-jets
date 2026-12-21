/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Transit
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

variable {L : Axis}

namespace Transit
variable (D : Transit X L i)

lemma differential :
    ∀ᶠ z in 𝓝 (0 : State × ℝ),
      deriv (fun t => D.time (z.1,t)) z.2 * L (X.vertex i (D.flow z)) = 1 ∧
      HasDerivAt (fun t => D.flow (z.1,t)) (unit L (X.vertex i) (D.flow z)) z.2 := by
  have ht : Tendsto (fun z : State × ℝ => (D.time z,z.1)) (𝓝 0) (𝓝 0) :=
    D.time_limit.prodMk_nhds continuousAt_fst.tendsto
  filter_upwards [ht.eventually (X.evolve_deriv (corner_cube i)),
    D.analytic.eventually_analyticAt,D.shift.eventually_nhds] with z he ha hs
  have h : AnalyticAt ℝ (fun t => (z.1,t)) z.2 := analyticAt_const.prod analyticAt_id
  have hd : HasDerivAt (fun t => D.time (z.1,t)) (deriv (fun t => D.time (z.1,t)) z.2) z.2 :=
    (ha.comp (f := fun t => (z.1,t)) h).differentiableAt.hasDerivAt
  have hf : HasDerivAt (fun t => D.flow (z.1,t))
      (deriv (fun t => D.time (z.1,t)) z.2 • X.vertex i (D.flow z)) z.2 :=
    he.scomp z.2 (h := fun t => D.time (z.1,t)) hd
  have hi : HasDerivAt (fun t => L (D.flow (z.1,t))) 1 z.2 :=
    ((hasDerivAt_id' z.2).const_add (L z.1)).congr_of_eventuallyEq (h.continuousAt.tendsto.eventually hs)
  have h₁ : deriv (fun t => D.time (z.1,t)) z.2 * L (X.vertex i (D.flow z)) = 1 := by
    simpa only [map_smul,smul_eq_mul] using (L.hasFDerivAt.comp_hasDerivAt _ hf).unique hi
  refine ⟨h₁,?_⟩
  rw [eq_inv_of_mul_eq_one_left h₁] at hf
  exact hf

lemma along :
    ∀ᶠ z in 𝓝 (0 : State × ℝ),
      HasDerivAt (fun t => D.flow (z.1,t)) (unit L (X.vertex i) (D.flow z)) z.2 :=
  D.differential.mono fun _ h => h.2

lemma time_factor :
    ∃ c : State × ℝ → ℝ, AnalyticAt ℝ c 0 ∧ c 0 = (X.speed L i)⁻¹ ∧
      ∀ᶠ z in 𝓝 0, D.time z = z.2 * c z := by
  obtain ⟨c,ha,hc,he⟩ := Division.last D.analytic D.time_zero
  have hd := D.differential.self_of_nhds.1
  rw [D.origin] at hd
  exact ⟨c,ha,hc.trans (eq_inv_of_mul_eq_one_left hd),he⟩

lemma positive :
    ∀ᶠ z in 𝓝 (0 : State × ℝ), 0 < z.2 * X.speed L i → 0 < D.time z := by
  obtain ⟨c,ha,hc,he⟩ := D.time_factor
  have h := (ha.continuousAt.mul continuousAt_const).eventually_const_lt
    (show 0 < c 0 * X.speed L i by rw [hc,inv_mul_cancel₀ D.moves]; exact one_pos)
  filter_upwards [he,h] with z hz hp hz₁
  rw [hz]
  change 0 < c z * X.speed L i at hp
  have hh := mul_pos hz₁ hp
  rw [mul_mul_mul_comm] at hh
  exact pos_of_mul_pos_left hh (mul_self_nonneg _)

lemma add :
    ∀ᶠ z in 𝓝 (0 : (State × ℝ) × ℝ),
      D.flow (z.1.1,z.1.2 + z.2) = D.flow (D.flow z.1,z.2) := by
  have hp : Tendsto (@Prod.fst (State × ℝ) ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  have hq : Tendsto (fun z : (State × ℝ) × ℝ => (D.flow z.1,z.2)) (𝓝 0) (𝓝 0) :=
    (D.tends.comp hp).prodMk_nhds continuousAt_snd.tendsto
  let α := fun z : (State × ℝ) × ℝ => D.time z.1
  let β := fun z : (State × ℝ) × ℝ => D.time (D.flow z.1,z.2)
  have ha : Tendsto α (𝓝 0) (𝓝 0) := D.time_limit.comp hp
  have hb : Tendsto β (𝓝 0) (𝓝 0) := D.time_limit.comp hq
  have hs : Tendsto (fun z : (State × ℝ) × ℝ => z.1.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp hp
  have hac : Tendsto (fun z => (α z,β z,z.1.1)) (𝓝 0) (𝓝 0) :=
    ha.prodMk_nhds (hb.prodMk_nhds hs)
  have hr : Tendsto (fun z => (z.1.1,α z + β z)) (𝓝 0) (𝓝 0) :=
    hs.prodMk_nhds (by simpa using ha.add hb)
  filter_upwards [hac.eventually (X.evolve_add (corner_cube i)),hr.eventually D.recover,
    hp.eventually D.shift,hq.eventually D.shift] with z he h₁ h₂ h₃
  change X.evolve (corner_cube i) (α z + β z) z.1.1 = D.flow (D.flow z.1,z.2) at he
  change D.time (z.1.1,L (X.evolve (corner_cube i) (α z + β z) z.1.1)-_) = _ at h₁
  change L (D.flow (D.flow z.1,z.2)) = L (D.flow z.1) + z.2 at h₃
  rw [he,h₃,h₂,add_assoc,add_sub_cancel_left] at h₁
  rw [← he,← h₁]
  rfl

lemma inverse :
    ∀ᶠ z in 𝓝 (0 : State × ℝ), D.flow (D.flow z,-z.2) = z.1 := by
  have ht : Tendsto (fun z : State × ℝ => (z,-z.2)) (𝓝 0) (𝓝 0) := by
    exact tendsto_id.prodMk_nhds (by simpa using (continuousAt_snd (p := (0:State × ℝ))).tendsto.neg)
  filter_upwards [ht.eventually D.add,
    (continuousAt_fst (p := (0:State × ℝ))).tendsto.eventually D.flow_zero] with z he h₀
  simpa [h₀] using he.symm

end Transit

end Cut
end System
end STLC3
