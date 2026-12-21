/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProbeDerivative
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


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


namespace Probe
variable (D : Probe F a f V W g)

def src (z : ℝ × ℝ) := D.rad z.1*(1+D.left z)
def dst (z : ℝ × ℝ) := D.rad z.1*(1+D.right z)
def finish (z : ℝ × ℝ) := evolve g (D.input z)

lemma left_limit : Tendsto (fun z : ℝ × ℝ => (z.1,D.left z)) (𝓝 0) (𝓝 0) :=
  continuousAt_fst.tendsto.prodMk_nhds (by
    rw [← show D.left 0 = 0 from D.left_zero _]
    exact D.left_analytic.continuousAt.tendsto)

lemma right_limit : Tendsto (fun z : ℝ × ℝ => (z.1,D.right z)) (𝓝 0) (𝓝 0) :=
  continuousAt_fst.tendsto.prodMk_nhds (by
    rw [← show D.right 0 = 0 from D.right_zero _]
    exact D.right_analytic.continuousAt.tendsto)

lemma src_eq : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), 0 < z.1 → D.start z = graph F a f (D.src z) :=
  D.left_limit.eventually (D.shape.plot_eq F a)

lemma finish_y (z : ℝ × ℝ) : Y F (D.finish z) = D.dst z := by
  change Y F (D.start z + (D.rad z.1*z.2) • D.value z) = _
  rw [map_add,map_smul,start,Shape.plot,map_smul,point_Y,dst,right,rad]
  simp only [smul_eq_mul]
  ring

lemma finish_z : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), 0 < z.1 →
    F.Z (D.finish z) - f (D.dst z) = D.rad z.1*z.2*D.effect z := by
  have ht : Tendsto D.ends (𝓝 0) (𝓝 0) := by
    have h := D.ends_analytic.continuousAt.tendsto
    rw [show D.ends 0 = 0 from D.ends_zero _] at h
    exact h
  filter_upwards [ht.eventually D.sec.eq,D.right_limit.eventually D.shape.eq] with z hc he hs
  change D.shape.G (z.1,D.right z) - D.shape.G (z.1,D.left z) =
    (D.right z-D.left z)*D.sec.C (D.ends z) at hc
  rw [right,add_sub_cancel_left] at hc
  have h : f (D.dst z) = D.rad z.1 * D.shape.G (z.1,D.right z) := he hs
  change F.Z (D.start z + (D.rad z.1*z.2) • D.value z) - _ = _
  rw [h,show D.start z = D.rad z.1 • point F a (1+D.left z,D.shape.G (z.1,D.left z))
    from rfl,map_add,map_smul,map_smul,point_Z,effect,normal_apply,right,sub_eq_iff_eq_add.mp hc]
  simp only [smul_eq_mul]
  ring

lemma radii : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), 0 < z.1 →
    D.src z ∈ Ioo 0 (2*D.rad z.1) ∧ D.dst z ∈ Ioo 0 (2*D.rad z.1) := by
  have hh : Ioo (-1:ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) one_pos
  filter_upwards [D.left_limit.eventually (continuousAt_snd.tendsto.eventually hh),
    D.right_limit.eventually (continuousAt_snd.tendsto.eventually hh)] with z hl hr hs
  have h : 0 < D.rad z.1 := pow_pos hs _
  have h₁ (v : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) : D.rad z.1*(1+v) ∈ Ioo 0 (2*D.rad z.1) := by
    rw [mul_comm 2]
    exact ⟨mul_pos h (by linarith only [hv.1]),mul_lt_mul_of_pos_left (by linarith only [hv.2]) h⟩
  exact ⟨h₁ _ hl,h₁ _ hr⟩

end Probe

end Cut
end System
end STLC3
