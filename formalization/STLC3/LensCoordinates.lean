/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModelLetters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable (C : Lens V)

def read (q : State) := C.lower (C.reflect (V.box.D.Y.read q))
def write (z : Space) := V.box.D.I (C.reflect (C.raised z))

@[simp] lemma read_zero : C.read 0 = 0 := by simp [read]
@[simp] lemma write_zero : C.write 0 = 0 := by simp [write,V.box.D.inv.zero]

lemma read_an : AnalyticAt ℝ C.read 0 :=
  C.lower_an.comp_of_eq ((C.reflect_an _).comp V.box.D.Y.analytic) (by simp)

lemma write_an : AnalyticAt ℝ C.write 0 :=
  V.box.D.inv.regular.comp_of_eq ((C.reflect_an _).comp C.raised_an) (by simp)

lemma read_limit : Tendsto C.read (𝓝 0) (𝓝 0) := by simpa using C.read_an.continuousAt.tendsto
lemma write_limit : Tendsto C.write (𝓝 0) (𝓝 0) := by simpa using C.write_an.continuousAt.tendsto

lemma return_state : ∀ᶠ q in 𝓝 0, C.write (C.read q) = q := by
  filter_upwards [V.box.D.inv.reverse] with q h
  simp only [write,read,C.raised_lower,C.reflect_twice,h]

lemma return_space : ∀ᶠ v in 𝓝 0, C.read (C.write v) = v := by
  have ht : Tendsto (C.reflect ∘ C.raised) (𝓝 0) (𝓝 0) := by
    simpa using ((C.reflect_an _).comp C.raised_an).continuousAt.tendsto
  filter_upwards [ht.eventually V.box.D.inv.hit] with z hz
  simp only [Function.comp_apply] at hz
  simp only [read,write,hz,C.reflect_twice,C.lower_raised]

def χ := Box.axes F ∘ C.read
def ψ := C.write ∘ (Box.axes F).symm
def field (i : Label m) := Box.axes F ∘ C.vector i ∘ (Box.axes F).symm

@[simp] lemma χ_zero : C.χ 0 = 0 := by simp [χ]
@[simp] lemma ψ_zero : C.ψ 0 = 0 := by simp [ψ]

lemma field_an (i : Label m) : AnalyticAt ℝ (C.field i) 0 :=
  ((Box.axes F).analyticAt _).comp ((C.vector_an i).comp_of_eq
    ((Box.axes F).symm.analyticAt _) (map_zero _))

lemma coordinates : Transport.Coordinates C.χ C.ψ 0 := by
  constructor
  · exact ((Box.axes F).analyticAt _).comp C.read_an
  · rw [C.χ_zero]
    exact C.write_an.comp_of_eq ((Box.axes F).symm.analyticAt _) (map_zero _)
  · simpa only [ψ,χ,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using C.return_state
  rw [C.χ_zero]
  have ht : Tendsto (Box.axes F).symm (𝓝 0) (𝓝 0) := by
    simpa using ((Box.axes F).symm.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually C.return_space] with q h
  simp [χ,ψ,h]

lemma x (q : State) : (C.read q).1 = V.x q := rfl
lemma y (q : State) : (C.read q).2.1 = C.η * V.Y₁ q := rfl
lemma z (q : State) : (C.read q).2.2 = V.Z₁ q - C.tilt.ζ (C.η * V.Y₁ q) := rfl

end Lens
end FastSector

end STLC3
