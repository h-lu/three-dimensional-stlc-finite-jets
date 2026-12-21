/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowScale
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

variable {D hv}
namespace Outward
variable (O : D.Outward v k c e) (hv : InCube v)
include O

lemma launches :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Tendsto (fun r => D.launch hv (s,r)) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ArcFlow.slice_limit (D.launch_an hv),
    (System.evolve_stationary hv O.rest).filter_mono nhdsWithin_le_nhds] with s hs h
  simpa only [launch,D.core_zero,h] using hs

lemma factors :
    ∃ R U : Pair → ℝ, AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ U 0 ∧ R 0 = 1 ∧ U 0 = c ∧
      ∀ᶠ p in 𝓝 (0:Pair), (D.track hv p).1 = p.2 * R p ∧
        (D.track hv p).2.1 = p.1*p.2^k * U p := by
  obtain ⟨R,hR,h₀,he⟩ := D.track_factor hv O.rest
  obtain ⟨G,hG,hg,hg'⟩ := D.track_forcing hv O.rest O.leading
  refine ⟨R,fun p => (G p).1,hR,(analytic_fst _).comp hG,h₀,congrArg Prod.fst hg,?_⟩
  exact (he.and hg').mono fun _ h => ⟨h.1,congrArg Prod.fst h.2⟩

lemma scaled (hL : 0 < L) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      let w := D.track hv (s,r)
      0 < w.1 ∧ 0 < w.2.1 ∧ L*w.2.1 < w.1^k ∧ w.1^k < M*w.2.1 := by
  obtain ⟨R,U,hR,hU,hr,hu,he⟩ := O.factors hv
  have hc := O.rise
  have hx : ∀ᶠ p in 𝓝 (0:Pair), 1/2 < R p ∧ R p < 2 ∧ c/2 < U p ∧ U p < 4*(c/2) :=
    (hR.continuousAt.eventually_const_lt (by rw [hr]; norm_num : (1:ℝ)/2 < R 0)).and
      ((hR.continuousAt.eventually_lt_const (by rw [hr]; norm_num : R 0 < 2)).and
       ((hU.continuousAt.eventually_const_lt (by rw [hu]; linarith : c/2 < U 0)).and
        (hU.continuousAt.eventually_lt_const (by rw [hu]; linarith : U 0 < 4*(c/2)))))
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), L*(s*(4*(c/2))) < (1/2:ℝ)^k :=
    (show ContinuousAt (fun s : ℝ => L*(s*(4*(c/2)))) 0 by fun_prop).continuousWithinAt
      |>.eventually_lt_const (by simp)
  filter_upwards [ArcFlow.at_axis he,ArcFlow.at_axis hx,ht,self_mem_nhdsWithin] with s he hx ht hs
  change 0 < s at hs
  refine ⟨2^k/(s*(c/2)),by positivity,?_⟩
  filter_upwards [he,hx,self_mem_nhdsWithin] with r hh hh' hp
  obtain ⟨ha,hb,hc',hd⟩ := hh'
  change 0 < r at hp
  dsimp only
  rw [hh.1,hh.2]
  have hR' : 0 < R (s,r) := (by norm_num : (0:ℝ)<1/2).trans ha
  exact ⟨mul_pos hp hR',monomial_range ((half_pos hc).trans hc') hs (half_pos hc) hL
    (pow_lt_pow_left₀ ha (by norm_num) O.pos.ne')
    (pow_lt_pow_left₀ hb hR'.le O.pos.ne') hc' hd ht hp⟩

lemma inside (ha : Outer k C A H) (hb : SmallEnd k B) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      Tendsto (fun r => (D.track hv (s,r)).2.1) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), (D.track hv (s,r)).1 ∈
        Ioo (B (D.track hv (s,r)).2.1) (A (D.track hv (s,r)).2.1) := by
  obtain ⟨L,hL,hb⟩ := hb
  filter_upwards [O.scaled hv hL,O.launches hv] with s hs hu
  obtain ⟨M,hM,he⟩ := hs
  have hy := D.Y.axis.continuousAt.tendsto.comp hu
  rw [D.Y.base.2.1] at hy
  have ht : Tendsto (fun r => (D.track hv (s,r)).2.1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy,he.mono fun _ h => h.2.1⟩
  refine ⟨ht,?_⟩
  filter_upwards [he,ht.eventually (ha.large M hM),ht.eventually hb] with r hr ha hb
  exact ⟨lt_of_pow_lt_pow_left₀ k hr.1.le (hb.2.trans_lt hr.2.2.1),
    lt_of_pow_lt_pow_left₀ k ha.1.le (hr.2.2.2.trans ha.2)⟩

end Outward
end Channel
end MonotoneChart
end STLC3
