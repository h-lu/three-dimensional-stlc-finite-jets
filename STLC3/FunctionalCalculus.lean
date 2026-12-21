/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace OperatorLift
open FormalMultilinearSeries

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {d : ℕ} {x : E} {y : ℝ} {T S : V →L[ℝ] V}
  {f : E × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ}

lemma monomial (d : ℕ) :
    HasFPowerSeriesAt (fun z : ℝ => z^d)
      (ofScalars ℝ (fun n => if n = d then (1:ℝ) else 0)) 0 := by
  let c := fun n : ℕ => if n = d then (1:ℝ) else 0
  have hr : (ofScalars ℝ c).radius = ⊤ :=
    radius_eq_top_of_eventually_eq_zero _ (by
      filter_upwards [eventually_gt_atTop d] with n hn
      exact ofScalars_eq_zero_of_scalar_zero _ (ite_eq_right hn.ne'))
  refine ⟨⊤,hr.ge,by simp,?_⟩
  intro z _
  have he : (fun n => (ofScalars ℝ c n) (fun _ => z)) =
      (fun n => if n = d then z^d else 0) := by
    funext n
    rw [ofScalars_apply_eq]
    by_cases hn : n = d <;> simp [c,hn]
  rw [zero_add]
  change HasSum (fun n => (ofScalars ℝ c n) (fun _ => z)) _
  rw [he]
  exact hasSum_ite_eq d _

lemma monomial_coeff (hp : HasFPowerSeriesAt f p 0)
    (h : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = y^d) (n : ℕ) :
    diag (p n) (0,1) = if n = d then (1:ℝ) else 0 := by
  let A := ContinuousLinearMap.inr ℝ E ℝ
  have hs := (show HasFPowerSeriesAt f p (A 0) by rwa [map_zero]).compContinuousLinearMap
  have he := hs.eq_formalMultilinearSeries_of_eventually (monomial d) h
  change (p.compContinuousLinearMap A).coeff n = _
  rw [he,coeff_ofScalars]


lemma sum_axis (e : V) (hp : HasFPowerSeriesAt f p 0)
    (h : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = y^d) (T : V →L[ℝ] V) :
    (series e p).sum (0,T) = (T^d) e := by
  have he : (fun n => (series e p n) (fun _ => ((0:E),T))) =
      (fun n => if n = d then (T^d) e else 0) := by
    funext n
    change eval e (p n) 0 T = _
    rw [axis,monomial_coeff hp h]
    by_cases hn : n = d <;> simp [hn]
  unfold FormalMultilinearSeries.sum
  rw [he]
  exact (hasSum_ite_eq d _).tsum_eq

lemma sum_eigen (e : V) {L : V →L[ℝ] ℝ} (he : L e = 1)
    (h : ∀ z, L (T z) = y * L z)
    (hp : HasSum (fun n => diag (p n) (x,y)) (f (x,y)))
    (hq : HasSum (fun n => eval e (p n) x T) ((series e p).sum (x,T))) :
    L ((series e p).sum (x,T)) = f (x,y) := by
  have hh := L.hasSum hq
  simp only [eigen he h] at hh
  exact hh.unique hp

lemma sum_project (e : V) {L : V →L[ℝ] W} (h : ∀ a b, L a = L b → L (T a) = L (S b))
    (ht : HasSum (fun n => eval e (p n) x T) ((series e p).sum (x,T)))
    (hs : HasSum (fun n => eval e (p n) x S) ((series e p).sum (x,S))) :
    L ((series e p).sum (x,T)) = L ((series e p).sum (x,S)) := by
  have hh := L.hasSum ht
  simp only [project h] at hh
  exact hh.unique (L.hasSum hs)


/-- A convergent operator extension of a normalized analytic germ.
The intertwining statement only needs the chosen linear projection. -/
theorem extension [CompleteSpace V] (e : V) (Q : V →L[ℝ] W)
    (hf : AnalyticAt ℝ f 0) (h : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = y^d) :
    ∃ (F : Arg E V → V) (r : ℝ), 0 < r ∧
      (∀ T, F (0,T) = (T^d) e) ∧
      ∀ {x : E} {T : V →L[ℝ] V}, ‖x‖ < r → ‖T‖ < r →
        AnalyticAt ℝ F (x,T) ∧
        (∀ {y : ℝ}, |y| < r → ∀ L : V →L[ℝ] ℝ, L e = 1 →
          (∀ z, L (T z) = y * L z) → L (F (x,T)) = f (x,y)) ∧
        ∀ {S : V →L[ℝ] V}, ‖S‖ < r → (∀ a b, Q a = Q b → Q (T a) = Q (S b)) →
          Q (F (x,T)) = Q (F (x,S)) := by
  obtain ⟨p,R,hp⟩ := hf
  have hq := (series e p).hasFPowerSeriesOnBall (radius_pos e (hp.r_pos.trans_le hp.r_le))
  obtain ⟨a,ha,h₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ z in 𝓝 (0:E × ℝ), HasSum (fun n => diag (p n) z) (f z) by
      filter_upwards [eball_mem_nhds (0 : E × ℝ) hp.r_pos] with z hz
      have hi := hp.hasSum hz
      rw [zero_add] at hi
      exact hi)
  have hh : ∀ᶠ z in 𝓝 (0:Arg E V), AnalyticAt ℝ (series e p).sum z ∧
      HasSum (fun n => eval e (p n) z.1 z.2) ((series e p).sum z) := by
    filter_upwards [hq.analyticAt.eventually_analyticAt,
      eball_mem_nhds (0:Arg E V) hq.r_pos] with z hz hz'
    have hi := hq.hasSum hz'
    rw [zero_add] at hi
    exact ⟨hz,hi⟩
  obtain ⟨b,hb,h₂⟩ := Metric.eventually_nhds_iff_ball.mp hh
  refine ⟨_,min a b,lt_min ha hb,sum_axis e hp.hasFPowerSeriesAt h,?_⟩
  intro x T hx ht
  have hs {S : V →L[ℝ] V} (hs : ‖S‖ < min a b) := h₂ (x,S) (by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (lt_min_iff.mp hx).2 (lt_min_iff.mp hs).2)
  refine ⟨(hs ht).1,?_,fun hS hQ => sum_project e hQ (hs ht).2 (hs hS).2⟩
  intro y hy L he hL
  have hi := h₁ (x,y) (by
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1)
  exact sum_eigen e he hL hi (hs ht).2

end OperatorLift
end STLC3
