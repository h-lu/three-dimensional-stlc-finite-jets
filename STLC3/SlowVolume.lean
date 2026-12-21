/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowCancel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}


def vol (F : Frame) (x y z : State) :=
  MonotoneChart.area F x y * F.Z z + MonotoneChart.area F y z * F.Z x +
  MonotoneChart.area F z x * F.Z y

lemma vol_cycle (F : Frame) (x y z : State) : vol F x y z = vol F y z x := by
  unfold vol
  ring

lemma vol_swap (F : Frame) (x y z : State) : vol F x y z = -vol F y x z := by
  unfold vol MonotoneChart.area det
  ring

@[simp] lemma vol_repeat (F : Frame) (x z : State) : vol F x x z = 0 := by
  linarith only [vol_swap F x x z]

@[simp] lemma vol_last (F : Frame) (x y : State) : vol F x y (F.point 0 1) = area F x y := by
  simp [vol,MonotoneChart.area,det]

lemma vol_add (F : Frame) (x y z r : State) :
    vol F (x+y) z r = vol F x z r + vol F y z r := by
  simp [vol,MonotoneChart.area,det]
  ring

lemma vol_scale (F : Frame) (x y z : State) (a : ℝ) :
    vol F (a • x) y z = a*vol F x y z := by
  simp [vol,MonotoneChart.area,det]
  ring

lemma vol_second (F : Frame) (x y z : State) (a : ℝ) :
    vol F x (a • y) z = a*vol F x y z := by
  rw [vol_cycle,vol_scale,← vol_cycle]

lemma vol_shear (F : Frame) (x y z : State) (a : ℝ) :
    vol F x (y-a • x) z = vol F x y z := by
  rw [vol_swap,sub_eq_add_neg,← neg_smul,vol_add,vol_scale,vol_repeat,mul_zero,add_zero,
    ← vol_swap]

def combine (x y z : State) (w : Space) := w.1 • x + w.2.1 • y + w.2.2 • z

/-- Cramer's rule uses the same orientation as the lifted arc. -/
def project (F : Frame) (x y z r : State) : Space :=
  (vol F r y z / vol F x y z, vol F r z x / vol F x y z, vol F r x y / vol F x y z)

lemma recover (h : vol F x y z ≠ 0) (w : Space) :
    project F x y z (combine x y z w) = w := by
  have hh (x y : State) : vol F x y x = 0 := by rw [vol_cycle,vol_cycle,vol_repeat]
  simp only [project,combine,vol_add,vol_scale,vol_repeat,hh,mul_zero,add_zero,zero_add,
    ← vol_cycle F x y z,vol_cycle F z x y,mul_div_cancel_right₀ _ h]

lemma solve (h : vol F x y z ≠ 0) (r : State) :
    combine x y z (project F x y z r) = r := by
  let A : Space →ₗ[ℝ] State :=
    { toFun := combine x y z
      map_add' := fun u v => by simp only [combine,Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := fun a v => by simp [combine,smul_add,smul_smul] }
  have he : Function.LeftInverse (project F x y z) A := recover h
  have hd : Module.finrank ℝ Space = Module.finrank ℝ State := by
    simp [State,Space,Module.finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp he.injective
  obtain ⟨w,rfl⟩ := hs r
  rw [he w]
  rfl

end Coupled
end STLC3
