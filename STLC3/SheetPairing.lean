/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FractionSheet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open SecondOrder

namespace Sheet
variable {A : Sheet} {V E W : Field} {z : Domain} {w s r : ℝ} {e : State}
    {π ψ : Domain → Axis}


lemma to_fraction {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : Domain → G}
    {v : G} (hn : A.τ z.1 ≠ 0) (hd : HasDerivAt (fun t => q (axisTime z A.τ t)) v 0) :
    HasDerivAt (fun t => q (z.1,t)) (A.τ z.1 • v) z.2 := by
  have hg : HasDerivAt (fun t => (t-z.2)*A.τ z.1) (A.τ z.1) z.2 := by
    simpa using ((hasDerivAt_id' z.2).sub_const z.2).mul_const (A.τ z.1)
  have hp := (show HasDerivAt (fun t => q (axisTime z A.τ t)) v
    ((z.2-z.2)*A.τ z.1) by simpa using hd).scomp z.2 hg
  apply hp.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change q _ = q _
  congr 1
  ext <;> simp [axisTime,mul_inv_cancel_right₀ hn]

def payment (A : Sheet) (V : Field) (z : Domain) := A.p z (V (A.q z))
def pairing (A : Sheet) (w : ℝ) (z : Domain) := A.p z (delta A.q w z)

namespace Solves
variable (h : A.Solves V z)
include h

lemma conserved : HasDerivAt (fun t => A.payment V (z.1,t)) 0 z.2 := by
  have he := to_fraction (q := A.payment V) h.duration (h.pairing h.field)
  simpa only [VectorField.lieBracket,sub_self,map_zero,smul_zero] using he

lemma radial_pairing (w : ℝ) : HasDerivAt (fun t => A.pairing w (z.1,t))
    ((w*deriv A.τ z.1)*A.payment V z) z.2 := by
  have he : HasDerivAt (fun t => A.pairing w (axisTime z A.τ t))
      (logRate A.τ z w * A.payment V z) 0 := by
    convert! h.p_rate.clm_apply (h.tangent w) using 1
    simp only [time_zero,adjoint,neg_apply,ContinuousLinearMap.comp_apply,
      map_add,map_smul,smul_eq_mul,payment]
    ring
  have hf := to_fraction (q := A.pairing w) h.duration he
  rw [smul_eq_mul,← mul_assoc,logRate,mul_div_cancel₀ _ h.duration] at hf
  exact hf

end Solves

lemma constant_interval {g : ℝ → ℝ} (hg : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt g 0 u)
    (hu : r ∈ Icc (0:ℝ) 1) : g r = g 1 := by
  refine (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt) ?_ hu
    (right_mem_Icc.mpr zero_le_one)
  intro t ht
  rw [(hg t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp

lemma full_segment (h : ∀ u ∈ Icc (0:ℝ) 1, A.Solves V (s,u)) (hu : r ∈ Icc (0:ℝ) 1)
    (w : ℝ) :
    A.payment V (s,r) = A.payment V (s,1) ∧
    A.pairing w (s,r) = A.pairing w (s,1) + (r-1)*(w*deriv A.τ s)*A.payment V (s,1) := by
  have he (u) (ht : u ∈ Icc (0:ℝ) 1) : A.payment V (s,u) = A.payment V (s,1) :=
    constant_interval (g := fun v => A.payment V (s,v)) (fun v hv => (h v hv).conserved) ht
  refine ⟨he _ hu,?_⟩
  let L := w*deriv A.τ s*A.payment V (s,1)
  have hv (u) (ht : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun v => A.pairing w (s,v)-v*L) 0 u := by
    have hd := (h u ht).radial_pairing w
    simp only [he u ht] at hd
    simpa only [one_mul,sub_self,L] using! hd.sub ((hasDerivAt_id' u).mul_const L)
  have hh := constant_interval hv hu
  dsimp [L] at hh
  linear_combination hh

end Sheet
end Transport
end STLC3
