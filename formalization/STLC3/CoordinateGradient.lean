/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateGain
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

def gradient (I : Space → State) (w : Space) (n : Axis) : Space →L[ℝ] ℝ :=
  n.comp (fderiv ℝ I w)

lemma gradient_eval (L : Space →L[ℝ] ℝ) (t a z : ℝ) :
    L (t,a,z) = t*L (1,0,0) + a*L (0,1,0) + z*L (0,0,1) := by
  have h : (t,a,z) = t • ((1,0,0):Space) + a • ((0,1,0):Space) + z • ((0,0,1):Space) := by
    ext <;> simp
  rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

def Pulls (Y : Coordinates) (I : Space → State) (q : State) :=
  ∀ (n : Axis) (v : State), n v = gradient I (Y.read q) n
    (fderiv ℝ Y.T q v,fderiv ℝ Y.A q v,fderiv ℝ Y.Z q v)

lemma Inverse.pulls (h : Inverse Y I L) : ∀ᶠ q in 𝓝 (0:State), Pulls Y I q := by
  have ht : Tendsto Y.read (𝓝 0) (𝓝 0) := by simpa using Y.analytic.continuousAt.tendsto
  filter_upwards [h.reverse.eventually_nhds,ht.eventually h.regular.eventually_analyticAt,
    Y.time.eventually_analyticAt,Y.axis.eventually_analyticAt,Y.height.eventually_analyticAt]
      with q he hi ht ha hz n v
  have hd := hi.differentiableAt.hasFDerivAt.comp (f := Y.read) q
    (ht.differentiableAt.hasFDerivAt.prodMk
      (ha.differentiableAt.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt))
  have hu := hd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  exact congrArg (fun f : State →L[ℝ] State => n (f v)) hu.symm

lemma Inverse.upward (h : Inverse Y I L) (hf : L (F.point 0 1) = (0,0,1))
    (hq : Tendsto Q (𝓝[>] 0) (𝓝 0)) (hn : ContinuousAt N 0)
    (hp : N 0 (F.point 0 1) = 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < gradient I (Y.read (Q s)) (N s) (0,0,1) := by
  have ht : Tendsto Y.read (𝓝 0) (𝓝 0) := by simpa using Y.analytic.continuousAt.tendsto
  have ha : AnalyticAt ℝ (fun w => fderiv ℝ I w (0,0,1)) 0 :=
    analytic_eval h.regular.fderiv analyticAt_const
  have hl := ha.continuousAt.tendsto
  simp only [h.differential.fderiv,ContinuousLinearEquiv.coe_coe] at hl
  have hu : L.symm (0,0,1) = F.point 0 1 := by rw [← hf,L.symm_apply_apply]
  rw [hu] at hl
  have hc : Continuous (fun p : Axis × State => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hv := (hc.tendsto (N 0,F.point 0 1)).comp
    ((hn.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds (hl.comp (ht.comp hq)))
  simp only [Function.comp_apply,hp] at hv
  exact hv.eventually_const_lt one_pos

/-- The normal annihilates the tangent and is strictly negative on
both fields. Its value on the limiting vertical direction is fixed. -/
structure Adverse (F : Frame) (X : System m) (i j : Label m) (Q : ℝ → State)
    (N : ℝ → Axis) : Prop where
  arc : AnalyticAt ℝ Q 0
  zero : Q 0 = 0
  normal : ContinuousAt N 0
  unit : N 0 (F.point 0 1) = 1
  negative : ∀ᶠ s in 𝓝[>] (0:ℝ), N s (radial Q s) = 0 ∧ N s (X.vertex i (Q s)) < 0 ∧
    N s (X.vertex j (Q s)) < 0

lemma Adverse.swap (h : Adverse F X i j Q N) : Adverse F X j i Q N :=
  ⟨h.arc,h.zero,h.normal,h.unit,h.negative.mono fun _ h => ⟨h.1,h.2.2,h.2.1⟩⟩

lemma Adverse.pointed (h : Adverse F X i j Q N) : Pointed Q := by
  have ht : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    simpa [h.zero] using h.arc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact ⟨(one.tuple_scalar identity).apply (tendsto_id.mono_left nhdsWithin_le_nhds) h.arc,ht⟩

end MonotoneChart
end STLC3
