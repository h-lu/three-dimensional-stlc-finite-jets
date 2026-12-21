/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateFlow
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

structure Section (Y : Coordinates) (I : Space → State) (w : Space) : Prop where
  hit : Y.read (I w) = w
  analytic : AnalyticAt ℝ I w
  inverse : ∀ᶠ p in 𝓝 (I w), I (Y.read p) = p

lemma Section.injective (h : Section Y I w)
    (ht : DifferentiableAt ℝ Y.T (I w)) (ha : DifferentiableAt ℝ Y.A (I w))
    (hz : DifferentiableAt ℝ Y.Z (I w))
    (h₁ : fderiv ℝ Y.T (I w) p = fderiv ℝ Y.T (I w) q)
    (h₂ : fderiv ℝ Y.A (I w) p = fderiv ℝ Y.A (I w) q)
    (h₃ : fderiv ℝ Y.Z (I w) p = fderiv ℝ Y.Z (I w) q) : p = q := by
  let L := (fderiv ℝ Y.T (I w)).prod ((fderiv ℝ Y.A (I w)).prod (fderiv ℝ Y.Z (I w)))
  have hL : HasFDerivAt Y.read L (I w) :=
    ht.hasFDerivAt.prodMk (ha.hasFDerivAt.prodMk hz.hasFDerivAt)
  have hI : AnalyticAt ℝ I (Y.read (I w)) := by rw [h.hit]; exact h.analytic
  have hd := hI.differentiableAt.hasFDerivAt.comp (I w) hL
  have hi := hd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h.inverse)
  have he : L p = L q := Prod.ext h₁ (Prod.ext h₂ h₃)
  have hu := congrArg (fderiv ℝ I (Y.read (I w))) he
  change (fderiv ℝ I (Y.read (I w)) ∘L L) p = (fderiv ℝ I (Y.read (I w)) ∘L L) q at hu
  rw [hi] at hu
  exact hu

structure Rates (X : System m) (i j : Label m) (Y : Coordinates) (I : Space → State)
    (k : Position.Kernel) (ρ : ℝ → ℝ) (t a z : ℝ) : Prop where
  sectionAt : Section Y I (t,a,z)
  axis : 0 < rate X i Y.A (I (t,a,z))
  time : 0 < rate X j Y.T (I (t,a,z))
  slope : rate X j Y.Z (I (t,a,z)) =
    Position.row k t (z/t) a * rate X j Y.T (I (t,a,z))
  axis_bound : t ≤ rate X i Y.A (I (t,a,z)) * ρ t
  time_bound : t ≤ rate X j Y.T (I (t,a,z)) * ρ t
  clock : ∃ d : ℝ, HasDerivAt ρ d t ∧ 1 ≤ d * rate X j Y.T (I (t,a,z))

def OnStrip (C : ℝ) (P : Space → Prop) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t → P (t,a,z)

/-- Two independent coordinate motions. The section need only be
analytic over positive t. The clock may be singular at the origin. -/
structure Chart (X : System m) (i j : Label m) where
  Y : Coordinates
  I : Space → State
  k : Position.Kernel
  C : ℝ
  M : ℝ
  ρ : ℝ → ℝ
  strip : Position.Strip k (fun _ => 0) (fun t => 2*t) C M
  hold_t : Integral X i Y.T
  hold_z : Integral X i Y.Z
  hold_a : Integral X j Y.A
  definable : Func I
  small : ∀ ε : ℝ, 0 < ε → OnStrip C (fun p => ‖I p‖ < ε)
  vanish : Tendsto ρ (𝓝[>] 0) (𝓝 0)
  positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ρ t
  rates : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
    Rates X i j Y I k ρ t a z

end MonotoneChart
end STLC3
