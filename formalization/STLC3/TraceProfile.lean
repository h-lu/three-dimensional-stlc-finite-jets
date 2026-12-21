/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JointPace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.ProfileExtraction

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {v u : β × ℝ → ℝ}


namespace Tracing
variable (P : Tracing V T v u) (S : Thin V T)
include P S


theorem profile_limit : Tendsto (profile T v u) (box V ℝ) (𝓝 1) :=
  (P.coefficient S).comp P.limit

lemma time_eq : ∀ᶠ z in box V ℝ, HasDerivAt (fun s => follow (paramTime T) u (z.1,s))
    (follow (along T v Track.clock) u z) z.2 := by
  filter_upwards [P.motion,tendsto_fst.eventually S.nonzero] with z hz hn
  have h := hz.const_mul (T z.1).F
  unfold pace at h
  rw [mul_div_cancel₀ _ hn] at h
  exact h

lemma position_eq : ∀ᶠ z in box V ℝ,
    HasDerivAt (fun s => follow (along T v Track.C) u (z.1,s))
      (follow (along T v Track.speed) u z + L₀ T z.1 * profile T v u z) z.2 := by
  filter_upwards [P.motion,tendsto_fst.eventually S.positive,
    P.limit.eventually (pack_analytic (P.site S))] with z hz hp hd
  unfold profile
  rw [mul_div_cancel₀ _ (show L₀ T z.1 ≠ 0 from hp.ne')]
  unfold follow coeff
  rw [add_sub_cancel]
  exact hd.differentiableAt.hasDerivAt.comp z.2 hz

end Tracing

namespace Joint
variable (J : Joint U V Y) (h : ∀ᶠ i in U, Thin V (sectionAt Y i))
include J h


theorem profiles : ∃ D : Pattern, ∀ᶠ i in U, ∃ v u : β × ℝ → ℝ,
    Tracing V (sectionAt Y i) v u ∧ D.On V (profile (sectionAt Y i) v u) := by
  obtain ⟨w,u,hp,ht⟩ := J.trace h
  obtain ⟨D,hD⟩ := hp.pattern (by
    filter_upwards [ht,h] with i hi hi'
    exact hi.profile_limit hi')
  refine ⟨D,?_⟩
  filter_upwards [ht,hD] with i hi hdi
  exact ⟨fibre w i,fibre u i,hi,hdi⟩

end Joint
end Comparison
end STLC3
