/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransitTransport
import Mathlib.Analysis.Calculus.MeanValue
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


lemma wronskian {I : Set ℝ} {f g : ℝ → ℝ} (hi : IsOpen I) (hc : IsPreconnected I)
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    (he : ∀ s ∈ I, f s * deriv g s - g s * deriv f s = 0)
    (hx : x ∈ I) (hy : y ∈ I) :
    f x * g y - g x * f y = 0 := by
  by_cases hn : ∃ s ∈ I, f s ≠ 0
  · obtain ⟨s,hs,hs'⟩ := hn
    obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hi.eventually_mem hs).and ((hf s hs).continuousAt.eventually_ne hs'))
    have hd (t) (ht : t ∈ ball s δ) : HasDerivAt (g / f) 0 t := by
      obtain ⟨h₁,h₂⟩ := hh t ht
      have h := (hg t h₁).differentiableAt.hasDerivAt.div
        (hf t h₁).differentiableAt.hasDerivAt h₂
      rw [mul_comm (deriv g t),he t h₁,zero_div] at h
      exact h
    obtain ⟨c,hc'⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball s δ).isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun _ ht => (hd _ ht).deriv)
    have heq : g =ᶠ[𝓝 s] fun t => c*f t := by
      filter_upwards [ball_mem_nhds s hδ] with t ht
      exact (div_eq_iff (hh t ht).2).mp (hc' t ht)
    have he' := hg.eqOn_of_preconnected_of_eventuallyEq
      (fun t ht => analyticAt_const.fun_mul (hf t ht)) hc hs heq
    rw [he' hx,he' hy]
    ring
  have hz : ∀ s ∈ I, f s = 0 := fun s h => by_contra fun he => hn ⟨s,h,he⟩
  simp [hz x hx,hz y hy]

lemma line_pair {J : ℝ → State} {I : Set ℝ} (hi : IsOpen I) (hc : IsPreconnected I)
    (ha : AnalyticOnNhd ℝ J I)
    (he : ∀ s ∈ I, area (Y F) F.Z (J s) (deriv J s) = 0)
    (hx : x ∈ I) (hy : y ∈ I) :
    area (Y F) F.Z (J x) (J y) = 0 := by
  refine wronskian (f := (Y F) ∘ J) (g := F.Z ∘ J) hi hc
    (fun t ht => ((Y F).analyticAt _).comp (ha t ht))
    (fun t ht => (F.Z.analyticAt _).comp (ha t ht)) ?_ hx hy
  intro s hs
  have hd := (ha s hs).differentiableAt.hasDerivAt
  rw [((Y F).hasFDerivAt.comp_hasDerivAt s hd).deriv,
    (F.Z.hasFDerivAt.comp_hasDerivAt s hd).deriv]
  exact he s hs

/-- A fixed small orbit time gives a nonsingular representative of
the common line even if the initial vector vanishes. -/
theorem fixed_direction {J : State × ℝ → State} (ha : AnalyticAt ℝ J 0)
    (ht : ∀ᶠ z in 𝓝 0, T F a (J z) = 0)
    (he : ∀ᶠ z in 𝓝 (0 : State × ℝ),
      area (Y F) F.Z (J z) (deriv (fun s => J (z.1,s)) z.2) = 0)
    (hn : ¬∀ᶠ s in 𝓝 0, J (0,s) = 0) :
    ∃ B : Field, AnalyticAt ℝ B 0 ∧ B 0 ≠ 0 ∧ T F a (B 0) = 0 ∧
      ∀ᶠ q in 𝓝 0, area (Y F) F.Z (J (q,0)) (B q) = 0 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.eventually_analyticAt.and (ht.and he))
  have h (q : State) (hq : q ∈ ball (0:State) δ) (s : ℝ) (hs : s ∈ ball (0:ℝ) δ) :=
    hh (q,s) (by simpa [mem_ball,dist_zero_right,Prod.norm_def] using
      (show ‖q‖ < δ ∧ ‖s‖ < δ by simpa [mem_ball] using And.intro hq hs))
  obtain ⟨s,hs,hs'⟩ := ((not_eventually.mp hn).and_eventually (ball_mem_nhds 0 hδ)).exists
  obtain ⟨h₁,h₂,_⟩ := h 0 (mem_ball_self hδ) s hs'
  refine ⟨fun q => J (q,s),h₁.comp (f := fun q => (q,s)) (analyticAt_id.prod analyticAt_const),
    hs,h₂,?_⟩
  filter_upwards [ball_mem_nhds (0:State) hδ] with q hq
  exact line_pair (J := fun x => J (q,x)) isOpen_ball (convex_ball _ _).isPreconnected
    (fun t ht => (h q hq t ht).1.comp (f := fun x => (q,x)) (analyticAt_const.prod analyticAt_id))
    (fun t ht => (h q hq t ht).2.2) (mem_ball_self hδ) hs'


end Cut
end System
end STLC3
