/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledKernel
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

/-- A genuine coordinate system at the origin, with a globally
definable representative for the local inverse. -/
structure Inverse (Y : Coordinates) (I : Space → State) (L : State ≃L[ℝ] Space) : Prop where
  forward : HasFDerivAt Y.read L.toContinuousLinearMap 0
  regular : AnalyticAt ℝ I 0
  tame : Func I
  zero : I 0 = 0
  hit : ∀ᶠ w in 𝓝 (0:Space), Y.read (I w) = w
  reverse : ∀ᶠ q in 𝓝 (0:State), I (Y.read q) = q

theorem Coordinates.inverse (h : HasFDerivAt Y.read L.toContinuousLinearMap 0) :
    ∃ I, Inverse Y I L := by
  obtain ⟨g,hg,hg₀,hi,hr⟩ := analytic_inverse Y.analytic h
  rw [Y.zero] at hg hg₀ hi
  obtain ⟨I,hI,he⟩ := analytic_germ hg
  have hy : Tendsto Y.read (𝓝 0) (𝓝 0) := by simpa using Y.analytic.continuousAt.tendsto
  refine ⟨I,h,hg.congr he,hI,he.self_of_nhds.symm.trans hg₀,?_,?_⟩
  · filter_upwards [he,hi] with w he hi
    rwa [← he]
  filter_upwards [hy.eventually he,hr] with x he hr
  rwa [← he]

lemma Inverse.tends (h : Inverse Y I L) : Tendsto I (𝓝 0) (𝓝 0) := by
  simpa [h.zero] using h.regular.continuousAt.tendsto

lemma Inverse.differential (h : Inverse Y I L) :
    HasFDerivAt I L.symm.toContinuousLinearMap 0 := by
  have hi := h.regular.differentiableAt.hasFDerivAt
  have hf : HasFDerivAt Y.read L.toContinuousLinearMap (I 0) := by rw [h.zero]; exact h.forward
  have h₀ := hf.comp 0 hi
  have h₁ := h₀.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h.hit)
  suffices he : L.symm.toContinuousLinearMap = fderiv ℝ I 0 by rw [he]; exact hi
  apply ContinuousLinearMap.ext
  intro p
  apply L.injective
  exact (L.apply_symm_apply p).trans (congrArg (fun f : Space →L[ℝ] Space => f p) h₁).symm

lemma Inverse.sections (h : Inverse Y I L) :
    ∀ᶠ w in 𝓝 (0:Space), Section Y I w := by
  filter_upwards [h.hit,h.regular.eventually_analyticAt,h.tends.eventually
    (Filter.Eventually.eventually_nhds h.reverse)] with w he ha hh
  exact ⟨he,ha,hh⟩

lemma onStrip {P : Space → Prop} (C : ℝ) (hp : ∀ᶠ w in 𝓝 (0:Space), P w) :
    OnStrip C P := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ rectangle C, P (t,y.1*t,y.2*t) := by
    apply tube (P := fun p => P (p.1,p.2.1*p.1,p.2.2*p.1)) (compact_rectangle C)
    intro y _
    have ht : Tendsto (fun p : Space => (p.1,p.2.1*p.1,p.2.2*p.1)) (𝓝 (0,y)) (𝓝 0) := by
      have hc : Continuous (fun p : Space => (p.1,p.2.1*p.1,p.2.2*p.1)) :=
        continuous_fst.prodMk ((continuous_snd.fst.mul continuous_fst).prodMk
          (continuous_snd.snd.mul continuous_fst))
      simpa using! hc.tendsto (0,y)
    exact ht.eventually hp
  unfold OnStrip
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hh ht a ha z hz
  have h := hh (a/t,z/t) ⟨normalize_axis ht ha,normalize_height ht hz⟩
  simpa only [div_mul_cancel₀ _ (ne_of_gt ht)] using h

lemma Inverse.small (h : Inverse Y I L) (C : ℝ) (ε : ℝ) (hε : 0 < ε) :
    OnStrip C (fun w => ‖I w‖ < ε) := by
  apply onStrip C
  filter_upwards [h.tends.eventually (ball_mem_nhds (0:State) hε)] with w hw
  rwa [dist_zero_right] at hw

end MonotoneChart
end STLC3
