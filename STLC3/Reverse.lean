/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Graphs
public import STLC3.Orientation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {T : ℝ} {u : Control m} {q : ℝ → State} {a : State}

lemma reflected_interval (T : ℝ) : MapsTo (fun t => T-t) (Icc 0 T) (Icc 0 T) :=
  fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

lemma reflected_measure (T : ℝ) :
    QuasiMeasurePreserving (fun t => T-t) (volume.restrict (Icc 0 T))
      (volume.restrict (Icc 0 T)) :=
  ((volume : Measure ℝ).measurePreserving_sub_left T).quasiMeasurePreserving.restrict (reflected_interval T)

lemma Admissible.reflect (hu : Admissible u T) : Admissible (fun t => u (T-t)) T :=
  ⟨hu.1.comp_quasiMeasurePreserving (reflected_measure T),
    fun _ ht => hu.2 _ (reflected_interval T ht)⟩

namespace System

def opposite (X : System m) : System m :=
  ⟨-X.drift,fun j => -X.input j,X.drift_analytic.neg,fun j => (X.input_analytic j).neg⟩

@[simp] lemma opposite_opposite (X : System m) : X.opposite.opposite = X := by
  cases X
  simp [opposite]

@[simp] lemma opposite_velocity (X : System m) (v : Input m) (a : State) :
    X.opposite.velocity v a = -X.velocity v a := by
  simp [velocity,opposite,Finset.sum_neg_distrib,add_comm]

@[simp] lemma opposite_vertex (X : System m) (j : Label m) (a : State) :
    X.opposite.vertex j a = -X.vertex j a := X.opposite_velocity _ _

/-- Reverse an actual bounded trajectory. Control values are reflected together
with time, and the equation holds off the reflected exceptional set. -/
theorem Solves.reflect (hq : X.Solves u a T q) (B : X.Region) (hT : 0 ≤ T)
    (hu : Admissible u T) (hb : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ B.r) :
    X.opposite.Solves (fun t => u (T-t)) (q T) T (fun t => q (T-t)) := by
  refine ⟨by simp,?_,?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨B.M,B.Mpos.le⟩)
    rw [uIcc_of_le hT]
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [dist_eq_norm,Real.dist_eq]
    have h := hq.step B hu hb (reflected_interval T ht) (reflected_interval T hs)
    rw [sub_sub_sub_cancel_left,abs_sub_comm t s] at h
    exact h
  · filter_upwards [(reflected_measure T).ae hq.equation] with t ht
    rw [opposite_velocity]
    have h := ht.scomp t (h := fun r => T-r) ((hasDerivAt_id' t).const_sub T)
    rw [neg_smul,one_smul] at h
    exact h

end System

namespace Frame

variable (F : Frame)

@[simp] lemma flip_flip : F.flip.flip = F := by
  apply ContinuousLinearEquiv.ext
  funext a
  exact Prod.ext rfl (neg_neg (F a).2)

lemma flip_residual (X : System m) (D : Plane →L[ℝ] ℝ) (j : Label m) (x : Plane) (z : ℝ) :
    F.flip.residual D (X.opposite.vertex j) x z =
      F.residual (-D) (X.vertex j) x (-z) := by
  simp [residual,normal]

lemma LowerAt.flip_neg {F : Frame} {G : Plane → ℝ} {A : ℝ} {x : Plane}
    (h : F.flip.LowerAt X.opposite G A x) : F.LowerAt X (-G) A x := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨-D,hD.neg,fun j => by simpa only [flip_residual,Pi.neg_apply] using h j⟩

end Frame
end STLC3
