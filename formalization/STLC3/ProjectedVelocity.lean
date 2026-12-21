/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisOrder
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

variable (W : Transit X L j)

/-- Velocity on the section after moving in the second field at a
point of the first field's orbit through the supplied base point. -/
def projected (_W : Transit X L j) (z : Param) :=
  fderiv ℝ D.foot (D.flow z) (eastField X L j (D.flow z))

lemma projected_analytic : AnalyticAt ℝ (D.projected W) 0 := by
  have hf : AnalyticAt ℝ (fderiv ℝ D.foot) (D.flow 0) := by
    rw [D.origin]; exact D.foot_regular.fderiv
  have hw : AnalyticAt ℝ (eastField X L j) (D.flow 0) := by rw [D.origin]; exact W.regular
  exact analytic_eval (hf.comp D.analytic_flow) (hw.comp D.analytic_flow)

lemma projected_deriv : ∀ᶠ z in 𝓝 (0:Param),
    HasDerivAt (fun s => D.foot (W.flow (D.flow z,s))) (D.projected W z) 0 := by
  have he := Division.slice W.along
  filter_upwards [D.tends.eventually D.foot_regular.eventually_analyticAt,D.tends.eventually he,
    D.tends.eventually W.flow_zero] with z ha he hz
  have hv := he.self_of_nhds
  rw [hz] at hv
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hz.symm

lemma castBack_flow : ∀ᶠ s in 𝓝 0, D.flow (D.castBack W s,s) = W.orbit.q s := by
  filter_upwards [W.orbit.q_tendsto.eventually D.retrieve,W.orbit.hit] with s he hs
  change L (W.orbit.q s) = s at hs
  rwa [hs] at he

lemma castBack_deriv : ∀ᶠ s in 𝓝 0,
    HasDerivAt (D.castBack W) (D.projected W (D.castBack W s,s)) s := by
  filter_upwards [D.castBack_flow W,W.orbit_deriv,
    W.orbit.q_tendsto.eventually D.foot_regular.eventually_analyticAt] with s he hd ha
  rw [projected,he]
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd

end Transit

def tilt (F : Frame) (θ b : ℝ) : Axis := F.Z - b • ordinate F θ

lemma tilt_eq (F : Frame) (θ b : ℝ) (p : State) :
    tilt F θ b p = F.Z p-b*ordinate F θ p := rfl

namespace Transit

variable (U : Transit X (T F a) i) (V' : Transit X (T F a) j)

/-- Coordinates are the ordinate, height, slope, then transverse time. -/
def pairing (θ : ℝ) (z : ((ℝ × ℝ) × ℝ) × ℝ) :=
  tilt F θ z.1.2 (U.projected V' (seat F a θ z.1.1,z.2))

lemma pairing_analytic (θ : ℝ) : AnalyticAt ℝ (U.pairing V' θ) 0 := by
  let E := ((ℝ × ℝ) × ℝ) × ℝ
  have ha := analytic_fst (0:E)
  have hb := ((seat F a θ).analyticAt _).comp ((analytic_fst _).comp ha)
  have hv := (U.projected_analytic V').comp_of_eq (hb.prod (analytic_snd _))
    (by simp [E])
  exact ((F.Z.analyticAt _).comp hv).fun_sub (((analytic_snd _).comp ha).fun_mul
    (((ordinate F θ).analyticAt _).comp hv))

def crossingError (θ : ℝ) (f : ℝ → ℝ) (y s : ℝ) :=
  U.pairing V' θ (((y,f y),deriv f y),s)

def difference (θ : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  F.Z (U.castBack V' s)-f (U.across V' (ordinate F θ) s)

lemma castBack_seat (θ : ℝ) : ∀ᶠ s in 𝓝 0, seat F a θ
    (U.across V' (ordinate F θ) s,F.Z (U.castBack V' s)) = U.castBack V' s :=
  (V'.orbit.q_tendsto.eventually U.foot_section).mono fun _ h => seat_restore θ h

lemma difference_deriv (θ : ℝ) (hu : U.Rises V' (ordinate F θ))
    (hf : ∀ᶠ y in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f y) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    HasDerivAt (U.difference V' θ f)
      (U.pairing V' θ (((U.across V' (ordinate F θ) s,F.Z (U.castBack V' s)),
        deriv f (U.across V' (ordinate F θ) s)),s)) s := by
  filter_upwards [(U.castBack_deriv V').filter_mono nhdsWithin_le_nhds,
    (U.castBack_seat V' θ).filter_mono nhdsWithin_le_nhds,hu.tends.eventually hf] with s hd he hf
  rw [pairing,he,tilt_eq]
  exact (F.Z.hasFDerivAt.comp_hasDerivAt _ hd).fun_sub
    (hf.hasDerivAt.comp s ((ordinate F θ).hasFDerivAt.comp_hasDerivAt s hd))

end Transit

end Cut
end System
end STLC3
