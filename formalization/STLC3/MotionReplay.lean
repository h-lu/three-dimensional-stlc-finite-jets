/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionCut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a b : Coeff ι} {X : System m} {l A : ℝ} {x y : State}

def start : UnitTime := ⟨0,left_mem_Icc.mpr zero_le_one⟩

lemma start_eq (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), path hv X z start = z.2 := by
  filter_upwards [integral hv X] with z he
  simpa [start] using he start

lemma prefix_endpoint (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), ∀ t : UnitTime,
      endpoint hv X (cut z.1 start t,z.2) = path hv X z t := by
  filter_upwards [cut_path hv X,start_eq hv X] with z he h₀ t
  have h := he start t
  rw [h₀] at h
  rw [endpoint,h,ContinuousMap.comp_apply,slice_finish]

lemma small_cut (hv : ∀ i, InCube (v i)) (X : System m)
    {P : Coeff ι × State → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), ∀ p r, P (cut z.1 p r,path hv X z p) := by
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [small_norm (path_analytic hv X).continuousAt (path_zero hv X) hd,
    small_norm (f := (Prod.fst : Coeff ι × State → _)) continuousAt_fst rfl hd] with z hp ha p r
  apply h
  rw [mem_ball,dist_zero_right,Prod.norm_def]
  exact max_lt ((cut_le _ _ _).trans_lt ha) (((path hv X z).norm_coe_le_norm p).trans_lt hp)

theorem replay (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), ∀ p r,
      path hv X.opposite (-cut z.1 p r,path hv X z p) = (path hv X z).comp (slice p r) := by
  filter_upwards [small_cut hv X (flip hv X),cut_path hv X] with z he hh p r
  exact (he p r).trans (hh p r)

theorem cut_route (hv : ∀ i, InCube (v i)) (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), Nonnegative z.1 → ∀ p r : UnitTime, p.val ≤ r.val →
      ∃ T ≤ budget z.1, X.Route L R (path hv X z p) (path hv X z r) T 0 0 := by
  filter_upwards [small_cut hv X (route hv X L R),cut_path hv X] with z he hh hz p r hp
  have hn : Nonnegative (cut z.1 p r) :=
    fun i t => mul_nonneg (sub_nonneg.mpr hp) (hz i (slice p r t))
  obtain ⟨T,hT,h⟩ := he p r hn
  refine ⟨T,hT.trans (mul_le_mul_of_nonneg_left (cut_le z.1 p r) (by positivity)),?_⟩
  simpa only [endpoint,hh p r,ContinuousMap.comp_apply,slice_finish] using h

end Motion
end STLC3
