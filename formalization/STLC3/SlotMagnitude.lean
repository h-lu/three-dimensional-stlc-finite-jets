/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EulerSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
open Tame.Preparation Scale
variable {g r : ℝ × ℝ → ℝ} {t : ℝ → ℝ}


lemma magnitude_slot (hg : AnalyticAt ℝ g 0) (hr : AnalyticAt ℝ r 0)
    (h : ∀ a : f.Pick j, along tiny (g ∘ a.path) ≲ₐ along tiny (r ∘ a.path)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc 0 (f.dur s j),
      |g (s,u)| ≤ C * |r (s,u)| := by
  have he : ∀ a : f.Pick j, ∃ d : ℝ, 0 < d ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), d * g (a.path s)^2 ≤ r (a.path s)^2 := by
    intro a
    obtain ⟨C,hC,hc⟩ := analytic_bound (hg.comp_of_eq a.analytic a.zero)
      (hr.comp_of_eq a.analytic a.zero) (h a)
    refine ⟨(C^2)⁻¹,by positivity,?_⟩
    filter_upwards [hc] with s hs
    have hh := (sq_le_sq₀ (by positivity) (by positivity)).mpr hs
    rwa [mul_pow,sq_abs,sq_abs,← inv_mul_le_iff₀ (by positivity : 0 < C^2)] at hh
  obtain ⟨d,hd,hh⟩ := ratio_uniform (hg.fun_pow 2) (hr.fun_pow 2) (fun _ => by positivity) he
  refine ⟨(Real.sqrt d)⁻¹,by positivity,?_⟩
  filter_upwards [hh] with s hs u hu
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_abs,sq_abs,inv_pow,Real.sq_sqrt hd.le,le_inv_mul_iff₀ hd]
  exact hs u hu

lemma magnitude_time (hg : AnalyticAt ℝ g 0) (hr : AnalyticAt ℝ r 0)
    (h : ∀ a : f.Pick j, along tiny (g ∘ a.path) ≲ₐ along tiny (r ∘ a.path))
    (ht : ∀ᶠ s in tiny, t s ∈ Icc 0 (f.dur s j)) :
    along tiny (fun s => g (s,t s)) ≲ₐ along tiny (fun s => r (s,t s)) := by
  obtain ⟨C,_,hc⟩ := magnitude_slot hg hr h
  apply Transport.Slot.limited (C := C)
  filter_upwards [hc.filter_mono tiny_le,ht] with s hs he
  exact hs _ he

end Hierarchy.Family
end STLC3
