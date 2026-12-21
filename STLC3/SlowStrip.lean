/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Twin.Scale
structure Wedge (D : Channel F X i) (v : Input m) (k : ℕ) (c δ C M : ℝ) (R : Kernel) : Prop where
  positive : 0 < δ
  strip : Strip R (floorX k δ) (fun _ => δ) C M
  link : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (floorX k δ t) δ, ∀ z ∈ Icc (-C) C,
    c/2*x^k ≤ D.across v (x,t,t*z) ∧
    D.climb v (x,t,t*z) = row R t z x * D.across v (x,t,t*z)

theorem Outward.wedge (O : D.Outward v k c e) (hm : |e/c| < M) (hc : M < C) :
    ∃ δ R, Wedge D v k c δ C M R := by
  obtain ⟨S,hS,ha,hz,hh⟩ := O.unit_slope
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp
    (lifted_tube ha (by rw [hz]; exact hm : |S 0| < M) hh C)
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hf := floor_limit O.pos hδ
  have ht : Tendsto (floorX k δ) (𝓝[>] 0) (𝓝 0) := hf.mono_right nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (floorX k δ t) δ, ∀ z ∈ Icc (-C) C,
      (c/2*x^k ≤ D.across v (x,t,t*z) ∧ D.climb v (x,t,t*z) =
        row (table S k) t z x * D.across v (x,t,t*z)) ∧
      AnalyticAt ℝ (lifted S) (x,t/x^k,z) ∧ |lifted S (x,t/x^k,z)| ≤ M ∧
        ‖MonotoneChart.vertical (lifted S) (x,t/x^k,z)‖ ≤ 1/10 := by
    filter_upwards [self_mem_nhdsWithin] with t hp x hx z hv
    change 0 < t at hp
    obtain ⟨ha,hb⟩ := floor_le O.pos hp hδ hx.1
    have hp' : (x,t/x^k) ∈ ball (0:Pair) r := by
      rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,
        abs_of_pos (div_pos hp (pow_pos ha _))]
      exact max_lt (hx.2.trans_lt (half_lt_self hr)) (hb.trans_lt (half_lt_self hr))
    obtain ⟨hl,hh⟩ := he _ hp' _ hv
    have hu := hl ha
    simp only [pack_scale k ha] at hu
    exact ⟨hu,hh⟩
  refine ⟨δ,table S k,hδ,⟨table_func hS k,floor_func O.pos _,Func.const _,
    ⟨(floor_func O.pos δ one (one.tuple_scalar identity)).scalar,_,ht⟩,
    FiniteGerm.const _,?_⟩,hs.mono fun _ h x hx z hz => (h x hx z hz).1⟩
  filter_upwards [hs,ht.eventually_lt_const hδ,self_mem_nhdsWithin] with t hs hw ht
  have hu (z) (hz : z ∈ Icc (-C) C) (x) (hx : x ∈ Icc (floorX k δ t) δ) :
      AnalyticAt ℝ (row (table S k) t z) x := by
    have hp : 0 < x := lt_of_lt_of_le (root_pos _ (abs_pos.mpr
      (div_ne_zero (ne_of_gt ht) hδ.ne'))) hx.1
    exact (hs _ hx _ hz).2.1.comp (f := fun x => (x,t/x^k,z))
      (analyticAt_id.prod ((analyticAt_const.fun_div (analyticAt_id.fun_pow k) (pow_pos hp k).ne').prod
        analyticAt_const))
  refine ⟨hw,hc,(abs_nonneg _).trans hm.le,
    fun z hz => ⟨fun x hx => (hu z hz x hx).differentiableAt,
      fun x hx => (hu z hz x hx).deriv.continuousAt⟩,
    fun z hz x hx => (hs _ hx _ hz).2.2.1,?_⟩
  intro z hz y hy x hx
  have hl := (convex_Icc (-C) C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => lifted S (x,t/x^k,u))
    (f' := fun u => MonotoneChart.vertical (lifted S) (x,t/x^k,u))
    (fun u hu => (vertical_deriv (hs _ hx _ hu).2.1).hasDerivWithinAt)
    (fun u hu => (hs _ hx _ hu).2.2.2) hy hz
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_div,← div_eq_inv_mul] at hl
  exact hl

end Channel
end MonotoneChart
end STLC3
