/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelVisit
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
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

namespace Channel
variable (D : Channel F X i)

variable {v w₁ : State} {W₁ : Field}

lemma normZ_limit (N : ℝ → Axis) (hn : ContinuousAt N 0)
    (hu : N 0 (F.point 0 1) = 1) (hq : Tendsto Q (𝓝[>] 0) (𝓝 0)) :
    Tendsto (D.normZ N Q) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto D.Y.read (𝓝 0) (𝓝 0) := by simpa using D.Y.analytic.continuousAt.tendsto
  have ha : AnalyticAt ℝ (fun w => fderiv ℝ D.I w (0,0,1)) 0 :=
    analytic_eval D.inv.regular.fderiv analyticAt_const
  have hl := ha.continuousAt.tendsto
  simp only [D.inv.differential.fderiv,ContinuousLinearEquiv.coe_coe] at hl
  have he : D.L.symm (0,0,1) = F.point 0 1 := by rw [← D.up,D.L.symm_apply_apply]
  rw [he] at hl
  have hc : Continuous (fun p : Axis × State => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hv := (hc.tendsto (N 0,F.point 0 1)).comp
    ((hn.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds (hl.comp (ht.comp hq)))
  simp only [Function.comp_apply,hu] at hv
  exact hv

def surplus (Q : ℝ → State) (V : Field) (s : ℝ) :=
  D.advantage Q V s / radial (D.Y.A ∘ Q) s

lemma lower (hq : Pointed Q) (hn : ContinuousAt N 0) (hu : N 0 (F.point 0 1) = 1)
    (ht : ∀ᶠ s in 𝓝[>] (0:ℝ), N s (radial Q s) = 0)
    (hi : ∀ᶠ s in 𝓝[>] (0:ℝ), N s (X.vertex i (Q s)) < 0)
    (hw : ∀ᶠ s in 𝓝[>] (0:ℝ), N s (W₁ (Q s)) < 0)
    (ha : Dial (D.Y.A ∘ Q))
    (hj : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.jacobian Q W₁ s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), -N s (W₁ (Q s)) / 2 ≤ D.surplus Q W₁ s := by
  have hz := D.normZ_limit N hn hu hq.zero
  filter_upwards [ha.radial_pos,D.field_negative hq.zero hi,hw,hj,D.normal_balance hq ht W₁,
    hz.eventually_const_lt one_pos,hz.eventually_le_const one_lt_two] with s hp hx hw hj he hz he'
  rw [surplus,le_div_iff₀ hp]
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [he]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hj.le hx.le,
    mul_le_mul_of_nonneg_left he' (mul_pos (neg_pos.mpr hw) hp).le]

end Channel
end MonotoneChart

namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius

variable (L : Channel F X l) {C : ℝ}

namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma still_transverse (hs : HasStill X R) (hv : v ∈ X.still)
    (h : w.Negative (X.velocity v)) : w.Transverse (X.velocity v) (5*b) := by
  obtain ⟨B⟩ := A.arc w
  have hα := A.penalty
  have hb : 0 < (b:ℝ) := A.width
  exact (h.slow B A.actual A.width (by linarith)
    (w.uniform_barrier A.actual hα A.pieces.options_mem A.reserve)
    (hs.allows hv _ _ _ _) hv.2.2).mono (by linarith)

lemma strong_conflict (hs : HasStill X R) (hv : v ∈ X.still)
    (h : w.WeakConflict (X.vertex l) (X.velocity v)) (ha : Dial (L.Y.A ∘ w.raised)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < L.jacobian w.raised (X.velocity v) s ∧
      d*w.price s ≤ L.surplus w.raised (X.velocity v) s := by
  obtain ⟨B⟩ := A.arc w
  have hb : 0 < (b:ℝ) := A.width
  have h₁ := h.left.transverse B A.actual A.width A.penalty (A.orientation.fields A.rest l)
    A.pieces A.reserve
  have h₂ := A.still_transverse hs hv h.right
  have hj := h.channel L B A.actual (X.velocity_analytic v) (by positivity) h₁ h₂ ha
  obtain ⟨_,_,he⟩ := h.left.raised A.actual (X.velocity_analytic (corner l))
  obtain ⟨d,hd,hw⟩ := h.right.raised A.actual (X.velocity_analytic v)
  have hp : Pointed w.raised :=
    ⟨(one.tuple_scalar identity).apply (tendsto_id.mono_left nhdsWithin_le_nhds)
      w.raised_analytic,w.raised_limit⟩
  have hl := L.lower hp w.normal_analytic.continuousAt (by simp [w.normal_zero,Frame.normal])
    (w.normal_tangent A.actual) (he.mono fun _ h => neg_pos.mp h.2.2)
    (hw.mono fun _ h => neg_pos.mp h.2.2) ha hj
  refine ⟨d/8,by positivity,?_⟩
  filter_upwards [hj,hl,hw] with s hj hl hw
  unfold Visit.drop at hw
  exact ⟨hj,by linarith only [hl,hw.1,hw.2.1]⟩

end Scene
end Hierarchy.Family
end STLC3
