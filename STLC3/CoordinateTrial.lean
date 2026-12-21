/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateDial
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

lemma Dial.slope (h : Dial T) (hf : FiniteGerm H)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), height H (T s) = Z s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), speed H (T s) * radial T s = radial Z s := by
  filter_upwards [right_open he,h.tends.eventually hf.velocity,h.analytic.eventually_analyticAt.filter_mono
    nhdsWithin_le_nhds] with s hs hv ha
  have hu : height H ∘ T =ᶠ[𝓝 s] Z := hs
  have hd := ((hv.comp s ha.differentiableAt.hasDerivAt).congr_of_eventuallyEq hu.symm).deriv
  rw [radial,radial,hd,smul_eq_mul,smul_eq_mul,mul_left_comm]

structure Trial (K : Space → ℝ) (C : ℝ) (T A Z : ℝ → ℝ) : Prop where
  time : Dial T
  axis : AnalyticAt ℝ A 0
  height : AnalyticAt ℝ Z 0
  side : ∀ᶠ s in 𝓝[>] (0:ℝ), A s ∈ Icc 0 (2*T s) ∧ |Z s| ≤ C*T s ∧
    K (T s,A s,Z s) * radial T s < radial Z s

lemma Trial.reparam (h : Trial K C T A Z) :
    ∃ U H, Lane U ∧ FiniteGerm H ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), |H t| ≤ C ∧ K (t,U t,Singular.height H t) < speed H t) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), U (T s) = A s ∧ Singular.height H (T s) = Z s := by
  obtain ⟨φ,hφ⟩ := h.time.reindex
  let H := fun t => Z (φ t)/t
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), Singular.height H (T s) = Z s := by
    filter_upwards [hφ.back,h.time.positive] with s hs ht
    simp only [Singular.height,H,hs,mul_div_cancel₀ _ ht.ne']
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), |H t| ≤ C := by
    filter_upwards [hφ.near.eventually h.side,hφ.hit,self_mem_nhdsWithin] with t hs he ht
    have hb := hs.2.1
    rw [he] at hb
    rwa [show H t = Z (φ t)/t from rfl,abs_div,abs_of_pos (show 0 < t from ht),div_le_iff₀
      (show 0 < t from ht)]
  have hf : FiniteGerm H := FiniteGerm.of_bound (one.div (hφ.pull h.height) identity) hh
  refine ⟨A ∘ φ,H,⟨hφ.pull h.axis,?_⟩,hf,?_,?_⟩
  · filter_upwards [hφ.near.eventually h.side,hφ.hit] with t hs he
    simpa only [Function.comp_apply,he] using hs.1
  · have hv := h.time.slope hf he
    filter_upwards [hφ.near.eventually h.side,hφ.hit,hh,hφ.near.eventually hv,hφ.near.eventually
      h.time.radial_pos,hφ.near.eventually he] with t hs ht hh hv hp hz
    have he := hs.2.2
    rw [← hz,← hv] at he
    rw [ht] at he
    exact ⟨hh,lt_of_mul_lt_mul_right he hp.le⟩
  filter_upwards [hφ.back,he] with s hs ht
  exact ⟨congrArg A hs,ht⟩

theorem DualBox.trials (B : DualBox X i j F) (hc : 1 < C) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ T A Z, Trial B.slope C T A Z →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ z : ℝ, |z| ≤ C*T s ∧ z < Z s ∧
        B.I (T s,A s,z) ∈ P.sets τ := by
  obtain ⟨P,hp⟩ := B.supply hc
  refine ⟨P,?_⟩
  filter_upwards [hp] with τ ht T A Z h
  obtain ⟨U,H,hu,hH,hh,he⟩ := h.reparam
  filter_upwards [h.time.tends.eventually (ht U H ⟨hu,hH,hh⟩),he] with s hs he
  rwa [he.1,he.2] at hs

end MonotoneChart
end STLC3
