/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace ArcFlow
open Division
variable {m e : ℕ} {X : System m} {v : Input m} {a : ℝ → ℝ}
    {Q : ℝ → State} {V : Field} {u : State}

/-- Motion along an analytic arc by a bounded analytic multiple of its
Euler derivative. The clock can run in either direction or stand still. -/
structure Clock (a : ℝ → ℝ) where
  run : Pair → ℝ
  analytic : AnalyticAt ℝ run 0
  init : ∀ᶠ x in 𝓝 (0:ℝ), run (0,x) = x
  fixed : ∀ᶠ t in 𝓝 (0:ℝ), run (t,0) = 0
  move : ∀ᶠ p in 𝓝 (0:Pair), HasDerivAt (fun t => run (t,p.2)) (a (run p)*run p) p.1

theorem clock_exists (F : Frame) (ha : AnalyticAt ℝ a 0) : Nonempty (Clock a) := by
  let X : System 0 := {
    drift := fun x => F.vertical (a (F.Z x)*F.Z x)
    input := fun _ _ => 0
    drift_analytic := (F.vertical.analyticAt _).comp
      ((ha.comp_of_eq (F.Z.analyticAt _) (map_zero F.Z)).fun_mul (F.Z.analyticAt _))
    input_analytic := fun _ => analyticAt_const }
  have hv : InCube (0:Input 0) := fun j => Fin.elim0 j
  have hX (x : State) : X.velocity 0 x = F.vertical (a (F.Z x)*F.Z x) := by
    simp [System.velocity,X]
  let g := fun z : Pair => X.evolve hv z.1 (F.vertical z.2)
  let r := F.Z ∘ g
  have hg : AnalyticAt ℝ g 0 := X.evolve_comp_analytic hv (analytic_fst _)
    ((F.vertical.analyticAt _).comp (analytic_snd _)) rfl (map_zero _)
  have hl := F.vertical.continuous.tendsto 0
  rw [map_zero] at hl
  have ht : Tendsto (fun z : Pair => (z.1,F.vertical z.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (hl.comp continuousAt_snd.tendsto)
  refine ⟨⟨r,(F.Z.analyticAt _).comp hg,?_,?_,?_⟩⟩
  · filter_upwards [hl.eventually X.evolve_zero_time] with x hx
    change F.Z (X.evolve hv 0 (F.vertical x)) = x
    rw [hx]; simp
  · have he := System.evolve_stationary (X := X) hv (by rw [hX]; simp)
    filter_upwards [he] with t ht
    change F.Z (X.evolve hv t (F.vertical 0)) = 0
    rw [map_zero,ht,map_zero]
  filter_upwards [ht.eventually (X.evolve_deriv hv)] with z hz
  have hd : HasDerivAt (fun t => g (t,z.2)) (X.velocity 0 (g z)) z.1 := hz
  have hh := F.Z.hasFDerivAt.comp_hasDerivAt _ hd
  rw [hX,Frame.vertical_apply,Frame.Z_point] at hh
  exact hh

namespace Clock
variable (D : Clock a)

lemma zero : D.run 0 = 0 := D.fixed.self_of_nhds
lemma limit : Tendsto D.run (𝓝 0) (𝓝 0) := by simpa only [D.zero] using D.analytic.continuousAt.tendsto

lemma factor :
    ∃ R : Pair → ℝ, AnalyticAt ℝ R 0 ∧ R 0 = 1 ∧ ∀ᶠ p in 𝓝 (0:Pair), D.run p = p.2 * R p := by
  obtain ⟨R,hR,h₀,he⟩ := Division.last D.analytic D.fixed
  have hd : HasDerivAt (fun x => D.run (0,x)) 1 0 :=
    (hasDerivAt_id' _).congr_of_eventuallyEq D.init
  exact ⟨R,hR,h₀.trans hd.deriv,he⟩

lemma along (hQ : AnalyticAt ℝ Q 0) :
    ∀ᶠ p in 𝓝 (0:Pair), HasDerivAt (fun t => Q (D.run (t,p.2)))
      (a (D.run p) • radial Q (D.run p)) p.1 := by
  filter_upwards [D.move,D.limit.eventually hQ.eventually_analyticAt] with p hp hh
  rw [radial,smul_smul]
  exact hh.differentiableAt.hasDerivAt.scomp p.1 (h := fun t => D.run (t,p.2)) hp

end Clock
end ArcFlow
end STLC3
