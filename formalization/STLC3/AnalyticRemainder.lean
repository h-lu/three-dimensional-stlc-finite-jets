/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Companion
public import STLC3.Implicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Companion
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℝ}

lemma matrix_analytic {c : E → Coeff (n+1)} {t : E → ℝ} {x : E}
    (hc : AnalyticAt ℝ c x) (ht : AnalyticAt ℝ t x) (r : ℝ) :
    AnalyticAt ℝ (fun u => r • matrix (c u) (t u)) x :=
  (analyticAt_const (v := r)).fun_smul
    (((ht.fun_smul analyticAt_const).fun_add analyticAt_const).fun_sub
      (((column n).analyticAt _).comp hc))

/-- Division by a monic polynomial with independently variable coefficients.
The scale r is chosen once inside the radius of the operator extension. -/
theorem remainder (hf : AnalyticAt ℝ f 0) (h : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = y^(n+1)) :
    ∃ (r : ℝ) (U : E × Coeff (n+1) × ℝ → ℝ) (R : E × Coeff (n+1) → Coeff (n+1)),
      0 < r ∧ AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ R 0 ∧
      U 0 = r^(n+1) ∧ (∀ c, R (0,c) = r^(n+1) • (-c)) ∧
      ∀ᶠ z in 𝓝 (0:E × Coeff (n+1) × ℝ),
        f (z.1,r*z.2.2) = U z * poly z.2.1 z.2.2 + ev z.2.2 (R (z.1,z.2.1)) := by
  let Q := ContinuousLinearMap.snd ℝ ℝ (Coeff (n+1))
  obtain ⟨F,d,hd,haxis,hF⟩ := OperatorLift.extension (start n) Q hf h
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖r • matrix (0:Coeff (n+1)) 0‖ < d :=
    ((show ContinuousAt (fun r : ℝ => ‖r • matrix (0:Coeff (n+1)) 0‖) 0 by
      fun_prop).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simpa using hd))
  obtain ⟨r,hr,hr'⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r
    from self_mem_nhdsWithin) hsmall).exists
  let G := fun z : E × Coeff (n+1) × ℝ => F (z.1,r • matrix z.2.1 z.2.2)
  have hx₀ : ‖(0:E)‖ < d := by simpa using hd
  have hG : AnalyticAt ℝ G 0 := by
    have hc := (analytic_fst _).comp (analytic_snd (0:E × Coeff (n+1) × ℝ))
    have ht := (analytic_snd _).comp (analytic_snd (0:E × Coeff (n+1) × ℝ))
    exact (hF hx₀ hr').1.comp (f := fun z : E × Coeff (n+1) × ℝ =>
      (z.1,r • matrix z.2.1 z.2.2)) (x := 0) ((analytic_fst _).prod (matrix_analytic hc ht r))
  let U := fun z => (G z).1
  let R := fun p : E × Coeff (n+1) => (G (p.1,p.2,0)).2
  have h₀ (c : Coeff (n+1)) : G (0,c,0) = r^(n+1) • ((1:ℝ),-c) := by
    exact (haxis _).trans (power_degree c 0 r)
  have hU : U 0 = r^(n+1) := by
    change (G (0,0,0)).1 = _
    rw [h₀]
    simp
  have hR : AnalyticAt ℝ R 0 := (analytic_snd _).comp
    (hG.comp (x := 0) (f := fun p : E × Coeff (n+1) => (p.1,p.2,(0:ℝ)))
      ((analytic_fst _).prod ((analytic_snd _).prod analyticAt_const)))
  refine ⟨r,U,R,hr,(analytic_fst _).comp hG,hR,hU,fun c => congrArg Prod.snd (h₀ c),?_⟩
  let Z := E × Coeff (n+1) × ℝ
  have ht : AnalyticAt ℝ (fun z : Z => r • matrix z.2.1 z.2.2) 0 :=
    matrix_analytic ((analytic_fst _).comp (analytic_snd _)) ((analytic_snd _).comp (analytic_snd _)) r
  have hs : AnalyticAt ℝ (fun z : Z => r • matrix z.2.1 0) 0 :=
    matrix_analytic ((analytic_fst _).comp (analytic_snd _)) analyticAt_const r
  have hx : ∀ᶠ z : Z in 𝓝 0, ‖z.1‖ < d :=
    continuousAt_fst.norm.eventually (gt_mem_nhds hx₀)
  have hy : ∀ᶠ z : Z in 𝓝 0, |r*z.2.2| < d :=
    (show ContinuousAt (fun z : Z => |r*z.2.2|) 0 by
      unfold Z; fun_prop).eventually (gt_mem_nhds (by simpa [Z] using hd))
  filter_upwards [hx,hy,ht.continuousAt.norm.eventually (gt_mem_nhds hr'),
    hs.continuousAt.norm.eventually (gt_mem_nhds hr')] with z hz hy ht hs
  obtain ⟨_,h₁,h₂⟩ := hF hz ht
  have h₃ : (G z).2 = R (z.1,z.2.1) := h₂ hs (project z.2.1 z.2.2 0 r)
  have h₄ : readout z.2.1 z.2.2 (G z) = f (z.1,r*z.2.2) :=
    h₁ hy _ (readout_start _ _) (eigen _ _ _)
  rw [← h₄,readout_apply,h₃,mul_comm]

end Companion
end STLC3
