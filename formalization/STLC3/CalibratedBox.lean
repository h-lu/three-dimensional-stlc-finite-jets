/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SignedBox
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

instance : Nonempty Tilt := ⟨⟨fun _ => 0,analyticAt_const,rfl⟩⟩

def tilt : Tilt :=
  Classical.epsilon (fun T : Tilt => ∀ k, V.order C.carrier = some k →
    T.Removes (C.across C.carrier) (C.climb C.carrier) k)

def raised (z : Space) : Space := (z.1,z.2.1,z.2.2 + C.tilt.ζ z.2.1)
def lower (z : Space) : Space := (z.1,z.2.1,z.2.2 - C.tilt.ζ z.2.1)

@[simp] lemma lower_zero : C.lower 0 = 0 := by simp [lower,C.tilt.zero]
@[simp] lemma raised_zero : C.raised 0 = 0 := by simp [raised,C.tilt.zero]
@[simp] lemma lower_raised (z : Space) : C.lower (C.raised z) = z := by simp [lower,raised]
@[simp] lemma raised_lower (z : Space) : C.raised (C.lower z) = z := by simp [lower,raised]

lemma raised_an : AnalyticAt ℝ C.raised 0 :=
  (analytic_fst _).prod (((analytic_fst _).comp (analytic_snd _)).prod
    (((analytic_snd _).comp (analytic_snd _)).fun_add
      (C.tilt.analytic.comp_of_eq ((analytic_fst _).comp (analytic_snd _)) rfl)))

lemma lower_an : AnalyticAt ℝ C.lower 0 :=
  (analytic_fst _).prod (((analytic_fst _).comp (analytic_snd _)).prod
    (((analytic_snd _).comp (analytic_snd _)).fun_sub
      (C.tilt.analytic.comp_of_eq ((analytic_fst _).comp (analytic_snd _)) rfl)))

def u (i : Label m) (z : Space) :=
  C.ε * V.box.D.longitudinal (corner i) (C.reflect (C.raised z))
def f (i : Label m) (z : Space) := C.across i (C.raised z)
def g (i : Label m) (z : Space) := C.climb i (C.raised z) - deriv C.tilt.ζ z.2.1 * C.f i z
def G (i : Label m) (v : ℝ × ℝ) := C.g i (v.1,v.2,0)
def vector (i : Label m) (z : Space) : Space := (C.u i z,C.f i z,C.g i z)

lemma u_an (i : Label m) : AnalyticAt ℝ (C.u i) 0 :=
  analyticAt_const.fun_mul ((V.box.D.longitudinal_an _).comp_of_eq
    ((C.reflect_an _).comp C.raised_an) (by simp))

lemma f_an (i : Label m) : AnalyticAt ℝ (C.f i) 0 :=
  (C.across_an i).comp_of_eq C.raised_an C.raised_zero

lemma g_an (i : Label m) : AnalyticAt ℝ (C.g i) 0 :=
  ((C.climb_an i).comp_of_eq C.raised_an C.raised_zero).fun_sub
    ((C.tilt.analytic.deriv.comp_of_eq ((analytic_fst _).comp (analytic_snd _)) rfl).fun_mul
      (C.f_an _))

lemma G_an (i : Label m) : AnalyticAt ℝ (C.G i) 0 :=
  (C.g_an i).comp_of_eq ((analytic_fst _).prod ((analytic_snd _).prod analyticAt_const)) rfl

lemma vector_an (i : Label m) : AnalyticAt ℝ (C.vector i) 0 :=
  (C.u_an _).prod ((C.f_an _).prod (C.g_an _))

lemma removed (hr : AxisChoice.Ready F X) (ho : V.order C.carrier = some k) :
    ∀ᶠ y in 𝓝 0, Taylor.row (C.G C.carrier) k y = 0 := by
  obtain ⟨a,c,ha,hf,_⟩ := C.leading hr ho
  obtain ⟨T,hT⟩ := Tilt.calibrate (C.across_an _) (C.climb_an C.carrier) ha hf
  have h : ∃ T : Tilt, ∀ n, V.order C.carrier = some n →
      T.Removes (C.across C.carrier) (C.climb C.carrier) n :=
    ⟨T,fun _ hn => (Option.some.inj (ho.symm.trans hn)) ▸ hT⟩
  have he : C.G C.carrier = C.tilt.corrected (C.across C.carrier) (C.climb C.carrier) := by
    ext
    simp [G,g,f,raised,Tilt.corrected,Tilt.sectionAt]
  rw [he]
  exact Classical.epsilon_spec h k ho

end Lens
end FastSector

end STLC3
