/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Calibration
public import STLC3.FareOrder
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

structure Lens (V : View H) where
  flip : Bool
  carrier : Label m

instance (V : View H) : Finite (Lens V) :=
  Finite.of_injective (fun C : Lens V => (C.flip,C.carrier))
    (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)

namespace Lens
variable (C : Lens V)

def ε (_ : Lens V) := Fan.sign V.sx
def η := Fan.sign C.flip

lemma ε_ne : C.ε ≠ 0 := Fan.sign_ne _
lemma η_ne : C.η ≠ 0 := Fan.sign_ne _
lemma ε_sq : C.ε*C.ε = 1 := by simp [ε,Fan.sign]; split <;> norm_num
lemma η_sq : C.η*C.η = 1 := by simp [η,Fan.sign]; split <;> norm_num

def reflect (z : Space) : Space := (C.ε*z.1,C.η*z.2.1,z.2.2)

lemma reflect_an (z : Space) : AnalyticAt ℝ C.reflect z :=
  (analyticAt_const.fun_mul (analytic_fst _)).prod
    ((analyticAt_const.fun_mul ((analytic_fst _).comp (analytic_snd _))).prod
      ((analytic_snd _).comp (analytic_snd _)))

@[simp] lemma reflect_zero : C.reflect 0 = 0 := by simp [reflect]
@[simp] lemma reflect_twice (z : Space) : C.reflect (C.reflect z) = z := by
  simp [reflect,← mul_assoc,C.ε_sq,C.η_sq]

def across (i : Label m) (z : Space) := C.η * V.box.D.across (corner i) (C.reflect z)
def climb (i : Label m) (z : Space) := V.box.D.climb (corner i) (C.reflect z)

lemma across_an (i : Label m) : AnalyticAt ℝ (C.across i) 0 :=
  analyticAt_const.fun_mul ((V.box.D.across_an _).comp_of_eq (C.reflect_an _) C.reflect_zero)

lemma climb_an (i : Label m) : AnalyticAt ℝ (C.climb i) 0 :=
  (V.box.D.climb_an _).comp_of_eq (C.reflect_an _) C.reflect_zero

lemma signed_leading {f : ℝ → ℝ} {a : ℝ} (hl : Leading k f a) (u v : ℝ) :
    Leading k (fun x => u * f (v*x)) (u * (v^k*a)) := by
  obtain ⟨g,hg,hg₀,he⟩ := hl
  have ht : AnalyticAt ℝ (fun x => v*x) 0 := analyticAt_const.fun_mul analyticAt_id
  have hu := ht.continuousAt.tendsto
  rw [mul_zero] at hu
  refine ⟨fun x => u * (v^k*g (v*x)),analyticAt_const.fun_mul (analyticAt_const.fun_mul
    (hg.comp_of_eq ht (mul_zero _))),by simp [hg₀],?_⟩
  filter_upwards [hu.eventually he] with x hx
  rw [hx,smul_eq_mul,mul_pow,smul_eq_mul]
  ring

lemma leading (hr : AxisChoice.Ready F X) (ho : V.order i = some k) :
    ∃ a c, a ≠ 0 ∧ Leading k (fun x => C.across i (x,0)) a ∧
      Leading k (fun x => C.climb i (x,0)) c := by
  obtain ⟨a,c,ha,hf,hg⟩ := V.finite_order hr ho
  refine ⟨_,C.ε^k*c,mul_ne_zero C.η_ne (mul_ne_zero (pow_ne_zero k C.ε_ne) ha),?_,?_⟩
  · simpa [across,reflect] using! signed_leading hf C.η C.ε
  simpa [climb,reflect] using! signed_leading hg 1 C.ε

end Lens
end FastSector

end STLC3
