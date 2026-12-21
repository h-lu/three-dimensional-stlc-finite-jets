/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FirstIntegrals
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

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

def area (F : Frame) (E W : State) := det (F.P E) (F.P W)
def side (F : Frame) (E : State) : Axis :=
  (F.P E) 1 • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).comp F.P -
    (F.P E) 0 • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).comp F.P

lemma side_eq (F : Frame) (E p : State) : side F E p = area F p E := by
  change _ * (F.P p) 0 - _ * (F.P p) 1 = _
  simp only [area,det,mul_comm]

def dual (F : Frame) (E W : State) : Axis := (area F W E)⁻¹ • side F E

lemma dual_eq (F : Frame) (E W p : State) : dual F E W p = area F p E / area F W E := by
  rw [dual,smul_apply,smul_eq_mul,side_eq,div_eq_inv_mul]

def Apart (F : Frame) (E W : State) := area F E W ≠ 0

lemma Apart.symm (h : Apart F E W) : Apart F W E := by
  unfold Apart area
  rw [det_swap]
  exact neg_ne_zero.mpr h

lemma Apart.ne (h : Apart F E W) : F.P E ≠ 0 := by
  intro he
  apply h
  simp [area,he,det]

lemma Apart.reverse (h : Apart F E W) : Apart F.flip (-E) (-W) := by
  simpa [Apart,area,det] using h

lemma dual_zero (F : Frame) (E W : State) : dual F E W E = 0 := by
  rw [dual_eq,area,det_self,zero_div]

lemma dual_unit (h : Apart F E W) : dual F E W W = 1 := by
  rw [dual_eq,div_self h.symm]

lemma dual_up (F : Frame) (E W : State) : dual F E W (F.point 0 1) = 0 := by
  simp [dual_eq,area,det]

lemma dual_reverse (F : Frame) (E W : State) : dual F.flip (-E) (-W) = -dual F E W := by
  apply ContinuousLinearMap.ext
  intro p
  simp [dual_eq,area,det]
  ring

lemma coordinates_equiv (h₁ : J E = 0) (h₂ : L₁ E = 1) (h₃ : L₂ E = 0)
    (g₁ : J W = 1) (g₂ : L₁ W = 0) (g₃ : L₂ W = 0)
    (k₁ : J q = 0) (k₂ : L₁ q = 0) (k₃ : L₂ q = 1) :
    ∃ L : State ≃L[ℝ] Space, ∀ p, L p = (J p,L₁ p,L₂ p) := by
  let f := (J.prod (L₁.prod L₂)).toLinearMap
  have hs : Function.Surjective f := by
    rintro ⟨t,a,z⟩
    refine ⟨t • W + a • E + z • q,?_⟩
    change (J _,L₁ _,L₂ _) = _
    simp [map_add,map_smul,h₁,h₂,h₃,g₁,g₂,g₃,k₁,k₂,k₃]
  have hd : Module.finrank ℝ State = Module.finrank ℝ Space := by
    simp [State,Space,Module.finrank_prod]
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact ⟨(LinearEquiv.ofBijective f ⟨hi,hs⟩).toContinuousLinearEquiv,fun _ => rfl⟩

end MonotoneChart
end STLC3
