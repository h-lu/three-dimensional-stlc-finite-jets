/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinOrientation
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

/-- Order the two positive first integrals before applying the strip comparison. -/
structure Ordered (D : Channel F X i) (V : Channel F X j) (C : ℝ) (Q : ℝ → State)
    (N : ℝ → Axis) : Prop extends Witness D V C Q where
  adverse : Adverse F X i j Q N
  offset : ∃ b, Nonempty (Offset F X j Q b)
  order : ∀ᶠ s in 𝓝[>] (0:ℝ), V.Y.A (Q s) ≤ D.Y.A (Q s)

namespace Ordered
open Branch
variable (w : Ordered D V C Q N)
include w

lemma inside (hC : C ≤ M) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), V.Y.A (Q s) ∈ Icc 0 (2*D.Y.A (Q s)) ∧
      |D.Y.Z (Q s)| ≤ M*D.Y.A (Q s) := by
  filter_upwards [w.order,w.left.positive,w.right.positive,w.first] with s he hl hr hf
  simp only [Function.comp_apply] at hl hr
  exact ⟨⟨hr.le,by linarith⟩,hf.le.trans (mul_le_mul_of_nonneg_right hC hl.le)⟩

lemma trial (H : Contact D V k c e) (B : Branch D V k)
    (hy : G.Y = coords D V) (hi : G.I = B.decode) (hc : C ≤ G.C) :
    Trial G.slope G.C (D.Y.A ∘ Q) (V.Y.A ∘ Q) (D.Y.Z ∘ Q) := by
  obtain ⟨b,⟨O⟩⟩ := w.offset
  have hb := D.strictly_below w.adverse w.left (orientation H.twin O w.right)
  refine ⟨w.left,w.right.analytic,D.Y.height.comp_of_eq w.adverse.arc w.adverse.zero,?_⟩
  filter_upwards [w.inside hc,w.left.tends.eventually G.rates,
    B.recover H w.toWitness,hb] with s hu hr he hb
  have hd := hr _ hu.1 _ hu.2
  have ht := hd.time
  have hz := hd.slope
  simp only [Function.comp_apply,hi,he,hy,coords] at ht hz
  refine ⟨hu.1,hu.2,?_⟩
  apply (mul_lt_mul_iff_left₀ ht).mp
  change 0 < radial (D.Y.Z ∘ Q) s * rate X j D.Y.A (Q s) -
    radial (D.Y.A ∘ Q) s * rate X j D.Y.Z (Q s) at hb
  rw [hz] at hb
  simp only [Chart.slope,Function.comp_apply]
  linarith only [hb]

end Ordered
end Twin
end MonotoneChart
end STLC3
