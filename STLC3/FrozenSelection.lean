/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrozenEuler
public import STLC3.CoordinateUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation
open Sheet
variable {f : Domain → ℝ} {g : ℝ → Domain → ℝ}
    {u a b r t d w v : ℝ → ℝ}


/-- A frozen scalar equals a fixed, definable scalar times factors
depending only on the freezing point. The latter need not be bounded
or differentiable. -/
theorem freeze_rate (hu : one.known u) (hf : one.known (fun s => f (path u s)))
    (hw : along tiny w ≲ₐ 1)
    (hg : ∀ᶠ s in tiny, ∀ᶠ y in 𝓝 (path u s), g s y = d s * f y)
    (hd : ∀ᶠ s in tiny, HasDerivAt (fun t => g s (follow u s (s*w s) t)) (v s) 0) :
    along tiny v ≲ₐ along tiny (fun s => g s (path u s)) := by
  refine frozen (d := d) hf hw (hg.mono fun _ he => he.self_of_nhds) ?_
  filter_upwards [hd,hg,(regular.scalar hu).filter_mono tiny_le,
    (regular.scalar hf).filter_mono tiny_le] with s hs he ha hb
  have ht := (follow_rate ha.differentiableAt (s*w s)).continuousAt.tendsto
  rw [follow_zero] at ht
  have hj : HasDerivAt (fun t => s+t*(s*w s)) (s*w s) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (s*w s)).const_add s
  have h₁ := (show HasDerivAt (fun z => f (path u z))
      (deriv (fun z => f (path u z)) s) (s+0*(s*w s)) by
    simpa using hb.differentiableAt.hasDerivAt).comp (0:ℝ) hj
  have h₂ := hs.unique ((h₁.const_mul (d s)).congr_of_eventuallyEq (ht.eventually he))
  rw [h₂,radial,smul_eq_mul]
  ring

lemma offset_bound {A : ℝ → Sheet} (hu : one.known u)
    (hb : along tiny u ≲ₐ 1) (hw : along tiny w ≲ₐ 1) :
    along tiny (fun s => (A s).offset u s (s*w s)) ≪ₐ along tiny (fun s => (A s).τ s) := by
  have he := (hw.mul_faint (euler_small hu hb))
  rw [one_mul] at he
  have ht := he.bounded (along tiny (fun s => (A s).τ s))
  rw [mul_comm] at ht
  have eq : along tiny (fun s => (A s).offset u s (s*w s)) =
      along tiny (fun s => (A s).τ s) * (along tiny w * along tiny (radial u)) := by
    apply along_eq.mpr
    refine Eventually.of_forall fun s => ?_
    change (A s).offset u s (s*w s) = (A s).τ s * (w s*radial u s)
    rw [offset,radial,smul_eq_mul]
    ring
  rwa [eq]

lemma logRate_bound {A : Sheet} (ht : one.known A.τ) (hw : along tiny w ≲ₐ 1) :
    along tiny (fun s => logRate A.τ (path u s) (s*w s)) ≲ₐ 1 := by
  obtain ⟨c,hc⟩ := logarithmic ht
  have hh := hw.mul_bound (tiny_bound hc)
  have he : along tiny (fun s => logRate A.τ (path u s) (s*w s)) =
      along tiny w * along tiny (fun s => radial A.τ s / A.τ s) := by
    apply along_eq.mpr
    refine Eventually.of_forall fun s => ?_
    change logRate A.τ (path u s) (s*w s) = w s*(radial A.τ s/A.τ s)
    simp only [logRate,path,radial,smul_eq_mul]
    ring
  rwa [he]

end Transport
end STLC3
