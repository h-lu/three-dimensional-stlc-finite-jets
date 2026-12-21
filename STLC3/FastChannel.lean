/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinAlign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

/-- A regular flow box. The first coordinate may be any increasing
longitudinal coordinate. The other two are first integrals. -/
structure Channel (F : Frame) (X : System m) (i : Label m) where
  Y : Coordinates
  I : Space → State
  L : State ≃L[ℝ] Space
  inv : Inverse Y I L
  up : L (F.point 0 1) = (0,0,1)
  height : HasFDerivAt Y.Z F.Z 0
  fast : 0 < rate X i Y.T 0
  axis : Integral X i Y.A
  level : Integral X i Y.Z

namespace Anchor
variable (U : Anchor F X i W)

def triple (J : Axis) : Coordinates where
  T := J
  A := U.T
  Z := U.Z
  base := ⟨map_zero _,U.time₀,U.height₀⟩
  time := J.analyticAt _
  axis := U.time
  height := U.height

theorem channel (hJ : J (F.point 0 1) = 0) (hm : 0 < J (X.vertex i 0)) :
    ∃ D : Channel F X i, D.Y = U.triple J := by
  let H := dual F (X.vertex i 0) W
  let e := (J (X.vertex i 0))⁻¹ • X.vertex i 0
  let q := W - J W • e - F.Z W • F.point 0 1
  have h₁ : J e = 1 := by rw [show e = _ • _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hm.ne']
  have h₂ : H e = 0 := by simp [e,H,dual_zero]
  have h₃ : F.Z e = 0 := by simp [e,U.flat]
  have hh : H W = 1 := dual_unit U.apart
  have hu : H (F.point 0 1) = 0 := dual_up _ _ _
  have hg : J q = 0 := by simp [q,hJ,h₁]
  have hk : H q = 1 := by simp [q,hu,h₂,hh]
  have hl : F.Z q = 0 := by simp [q,h₃]
  obtain ⟨L,hL⟩ := coordinates_equiv hg hk hl h₁ h₂ h₃ hJ hu (F.Z_point 0 1)
  have hd : HasFDerivAt (U.triple J).read L.toContinuousLinearMap 0 := by
    rw [show L.toContinuousLinearMap = J.prod (H.prod F.Z) from ContinuousLinearMap.ext hL]
    exact J.hasFDerivAt.prodMk (U.dt.prodMk U.dz)
  obtain ⟨I,hI⟩ := Coordinates.inverse hd
  refine ⟨⟨_,I,L,hI,?_,U.dz,?_,U.hold_t,U.hold_z⟩,rfl⟩
  · rw [hL,hJ,hu,Frame.Z_point]
  change 0 < fderiv ℝ J 0 (X.vertex i 0)
  rwa [J.hasFDerivAt.fderiv]

end Anchor
namespace Channel
variable (D : Channel F X i)

def core (x : ℝ) := D.I (x,0,0)

lemma core_analytic : AnalyticAt ℝ D.core 0 :=
  D.inv.regular.comp_of_eq (analyticAt_id.prod (analyticAt_const.prod analyticAt_const)) rfl

@[simp] lemma core_zero : D.core 0 = 0 := D.inv.zero

lemma core_limit : Tendsto D.core (𝓝 0) (𝓝 0) :=
  by simpa using D.core_analytic.continuousAt.tendsto

lemma core_coords : ∀ᶠ x in 𝓝 (0:ℝ),
    D.Y.T (D.core x) = x ∧ D.Y.A (D.core x) = 0 ∧ D.Y.Z (D.core x) = 0 := by
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ),(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  exact (ht.eventually D.inv.sections).mono fun _ h => h.coords

end Channel
end MonotoneChart
end STLC3
