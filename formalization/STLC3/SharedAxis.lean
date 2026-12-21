/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlatDet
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


/-- Equality of the unoriented orbit germs is tested after using the
transverse coordinate itself as their common parameter. -/
def Distinct (X : System m) (L : Axis) :=
  ∀ i j, 0 < X.speed L i → X.speed L j < 0 →
    ∀ (G : X.Orbit L i) (J : X.Orbit L j), ¬ G.q =ᶠ[𝓝 0] J.q

namespace Transit
variable (D : Transit X L i)

lemma axis_limit : Tendsto (fun s : ℝ => ((0:State),s)) (𝓝 0) (𝓝 0) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

def orbit : X.Orbit L i where
  moves := D.moves
  time t := D.time (0,t)
  analytic := D.analytic.comp (f := fun s => (0,s)) (analyticAt_const.prod analyticAt_id)
  zero := D.zero
  hit := by
    filter_upwards [axis_limit.eventually D.hit] with t ht
    simpa using ht

lemma orbit_eq (G : X.Orbit L i) : G.q =ᶠ[𝓝 0] D.orbit.q := by
  have ht : Tendsto (fun t => ((0:State),G.time t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (by simpa [G.zero] using G.analytic.continuousAt.tendsto)
  filter_upwards [ht.eventually D.recover,G.hit] with t hh he
  simp only [he,map_zero,sub_zero] at hh
  exact congrArg (fun s => X.evolve (corner_cube i) s 0) hh.symm

lemma orbit_deriv :
    ∀ᶠ t in 𝓝 0, HasDerivAt D.orbit.q (eastField X L i (D.orbit.q t)) t :=
  axis_limit.eventually D.along

lemma equal_orbit (E : Transit X L j)
    (h : ∀ᶠ t in 𝓝 0, joined X L i j (D.orbit.q t) = 0) :
    D.orbit.q =ᶠ[𝓝 0] E.orbit.q := by
  have hw : AnalyticAt ℝ (eastField X L j) 0 :=
    unit_analytic (X.velocity_analytic _) E.moves
  obtain ⟨B,hb,_,he⟩ := Average.factor hw
  let q := fun t => (D.orbit.q t,E.orbit.q t)
  have ht : Tendsto q (𝓝 0) (𝓝 0) := D.orbit.q_tendsto.prodMk_nhds E.orbit.q_tendsto
  have hq : AnalyticAt ℝ q 0 := D.orbit.q_analytic.prod E.orbit.q_analytic
  have ha : AnalyticAt ℝ B (q 0) := by
    rw [show q 0 = 0 from Prod.ext D.orbit.q_zero E.orbit.q_zero]
    exact hb
  have hu := D.orbit.q_analytic.fun_sub E.orbit.q_analytic
  have hh : ∀ᶠ t in 𝓝 0, D.orbit.q t - E.orbit.q t = 0 := by
    apply Division.homogeneous hu (ha.comp hq) (by simp)
    filter_upwards [D.orbit_deriv,E.orbit_deriv,ht.eventually he,h] with t hd hd' he h
    have h' : eastField X L i (D.orbit.q t) = eastField X L j (D.orbit.q t) := by
      apply sub_eq_zero.mp
      exact h
    rw [(hd.fun_sub hd').deriv,h']
    exact he
  exact hh.mono fun _ h => sub_eq_zero.mp h

lemma different (h : Distinct X L) (hi : 0 < X.speed L i) (hj : X.speed L j < 0) :
    ¬ ∀ᶠ t in 𝓝 0, joined X L i j (D.orbit.q t) = 0 := by
  obtain ⟨E⟩ := transit_exists hj.ne
  exact fun he => h i j hi hj _ _ (D.equal_orbit E he)

end Transit

lemma distinct_mag (h : Distinct X (T F a))
    (hi : 0 < X.speed (T F a) i) (hj : X.speed (T F a) j < 0) :
    ¬ ∀ᶠ q in 𝓝 0, magnitude F (joined X (T F a) i j) q = 0 := by
  obtain ⟨D⟩ := transit_exists hi.ne'
  intro he
  apply D.different h hi hj
  filter_upwards [D.orbit.q_tendsto.eventually (he.and (joined_tangent hi.ne' hj.ne))]
    with t ht
  exact (magnitude_zero ht.2).mp ht.1


end Cut
end System
end STLC3
