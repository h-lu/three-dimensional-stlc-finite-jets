/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowDefect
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

lemma fast_positive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.Y.T (flow X i 0 s) := by
  have ha : AnalyticAt ℝ (flow X i 0) 0 :=
    X.evolve_comp_analytic (corner_cube i) analyticAt_id analyticAt_const rfl rfl
  have he : flow X i 0 0 = 0 := X.evolve_zero _
  have hd := (measured X i D.Y.time).self_of_nhds
  change HasDerivAt (D.Y.T ∘ flow X i 0) (rate X i D.Y.T (flow X i 0 0)) 0 at hd
  rw [he] at hd
  exact (Leading.of_deriv (D.Y.time.comp_of_eq ha he) (by simp [D.Y.base.1,he]) hd).pos D.fast

lemma fast_box : ∀ᶠ p in 𝓝 (0:ℝ × State),
    ContinuousAt (Function.uncurry (X.evolve (corner_cube i))) p ∧
    ContinuousAt D.Y.T (flow X i p.2 p.1) ∧
    D.Y.A (flow X i p.2 p.1) = D.Y.A p.2 ∧
    D.Y.Z (flow X i p.2 p.1) = D.Y.Z p.2 ∧
    D.I (D.Y.read (flow X i p.2 p.1)) = flow X i p.2 p.1 := by
  have ht := X.evolve_tendsto (corner_cube i)
  filter_upwards [(X.evolve_analytic (corner_cube i)).eventually_analyticAt,
    ht.eventually D.Y.time.eventually_analyticAt,D.axis,D.level,ht.eventually D.inv.reverse]
    with p hp ha hg hh hi
  exact ⟨hp.continuousAt,ha.continuousAt,hg,hh,hi⟩

lemma advance (ht : 0 < t) :
    ∀ᶠ p in 𝓝 (0:State × ℝ), D.Y.T p.1 ≤ p.2 →
      ∃ s ∈ Icc 0 t, flow X i p.1 s = D.I (p.2,D.Y.A p.1,D.Y.Z p.1) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp D.fast_box
  obtain ⟨r,hr,h₀,h₁⟩ := (D.fast_positive.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min ht hε)))).exists
  have hr' := (lt_min_iff.mp h₁)
  have h (s : ℝ) (hs : s ∈ Icc 0 r) (q : State) (hq : ‖q‖ < ε) :
      (s,q) ∈ ball (0:ℝ × State) ε := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact max_lt (hs.2.trans_lt hr'.2) hq
  have h₂ := he _ (h r (right_mem_Icc.mpr h₀.le) 0 (by simpa using hε))
  have h₃ : ContinuousAt (fun p : State × ℝ => (r,p.1)) 0 := by fun_prop
  have h₄ := h₂.1.comp (x := (0:State × ℝ)) (f := fun p : State × ℝ => (r,p.1)) h₃
  have ha : ContinuousAt (fun p : State × ℝ => D.Y.T (flow X i p.1 r)) 0 :=
    h₂.2.1.comp (f := fun p : State × ℝ => flow X i p.1 r) h₄
  have hm : ∀ᶠ p in 𝓝 (0:State × ℝ), p.2 < D.Y.T (flow X i p.1 r) :=
    continuousAt_snd.eventually_lt ha hr
  filter_upwards [hm,continuousAt_fst.eventually X.evolve_zero_time,
    continuousAt_fst.eventually (ball_mem_nhds (0:State) hε)] with p hm hz hp hx
  rw [dist_zero_right] at hp
  have hc : ContinuousOn (D.Y.T ∘ flow X i p.1) (Icc 0 r) := by
    intro s hs
    have hh := he _ (h s hs p.1 hp)
    exact (hh.2.1.comp (f := flow X i p.1) (hh.1.comp (f := fun t => (t,p.1))
      (by fun_prop))).continuousWithinAt
  have hu : flow X i p.1 0 = p.1 := hz _
  obtain ⟨s,hs,hh⟩ := intermediate_value_Icc h₀.le hc
    (show p.2 ∈ Icc ((D.Y.T ∘ flow X i p.1) 0) ((D.Y.T ∘ flow X i p.1) r)
      from ⟨by rwa [Function.comp_apply,hu],hm.le⟩)
  obtain ⟨_,_,hA,hZ,hI⟩ := he _ (h s hs p.1 hp)
  change D.Y.T (flow X i p.1 s) = p.2 at hh
  rw [Coordinates.read,hh,hA,hZ] at hI
  exact ⟨s,⟨hs.1,hs.2.trans hr'.1.le⟩,hI.symm⟩

end Channel
end MonotoneChart
end STLC3
