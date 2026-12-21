/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpatialScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open Taylor Polynomial
variable {w : PlaneWeight} {δ L k l : ℕ} {f : ℝ × ℝ → ℝ} {p q : ℝ[X]} {a b : ℝ}
open MonotoneChart
variable {t K : ℕ} {v : Space} {A : Space → ℝ} {U : ℝ × Space → ℝ}

theorem expand_space (hA : AnalyticAt ℝ A 0) (h : w.Allows δ K (traceAt A))
    (hL : 0 < L) (hk : K ≤ L) (ht : t ≤ δ) (ht' : t ≤ L) :
    ∃ p U, w.Part t L δ K A p U := by
  obtain ⟨p,G,hp,hG⟩ := expand (trace_an hA) h
  obtain ⟨B,hB,he⟩ := vertical hA
  let m := δ-t + (L-K)
  let P := fun z : ℝ × Space => (z.1,foot z.2)
  have hP (v : Space) : AnalyticAt ℝ P (0,v) :=
    (analytic_fst _).prod ((foot_an _).comp (analytic_snd _))
  let U := fun z : ℝ × Space =>
    G (P z) + z.1^m * (z.2.2.2 * B (w.zoom t L z))
  refine ⟨p,U,hp,?_,?_,?_⟩
  · intro v hv
    exact ((hG.analytic (foot v)).comp_of_eq (hP _) rfl).fun_add
      (((analytic_fst _).fun_pow _).fun_mul
        ((((analytic_snd _).comp (analytic_snd _)).comp (analytic_snd _)).fun_mul
          (hB.comp_of_eq (w.zoom_an _ _ _) (w.zoom_zero hL hv))))
  · intro v hv hx hd
    have hz : v.2.2 = 0 ∨ 0 < m := by
      by_cases hy : v.2.2 = 0
      · exact .inl hy
      right
      have := Or.resolve_right hv hy
      have := hd.resolve_right hy
      unfold m
      omega
    have hv' := hG.value (foot v) hx
    rcases hz with hz|hz
    · simp only [U,P,hz,zero_mul,mul_zero,add_zero]; exact hv'
    simp only [U,P,zero_pow hz.ne',zero_mul,add_zero]; exact hv'
  intro v hv
  have hw := (w.zoom_an t L (0,v)).continuousAt.tendsto
  rw [w.zoom_zero hL hv] at hw
  have hh : ∀ᶠ z in 𝓝 ((0:ℝ),v),
      z.1^K * G (P z) = z.1^δ * traceAt A (foot (w.zoom t L z)) :=
    (hP v).continuousAt.eventually (hG.local_eq (foot v))
  filter_upwards [hw.eventually he,hh] with z hz hq
  have hm : K + m = δ + (L-t) := by unfold m; omega
  unfold U
  rw [mul_add,hq,← mul_assoc (z.1^K),← pow_add,hm,pow_add,hz]
  simp only [zoom]
  ring

end FastSector.PlaneWeight

end STLC3
