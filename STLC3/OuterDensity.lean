/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OuterRates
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

variable {R : Kernel}
def slowCost (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :=
  t / D.across v (A t,t,Singular.height H t)
def fastCost (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :=
  (radial A t - D.slowCost v A H t * D.longitudinal v (A t,t,Singular.height H t)) /
    rate X i D.Y.T (D.target A H t)

lemma long_bound (D : Channel F X i) (hz : X.velocity v 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 (0:Space), |D.longitudinal v p| ≤ K * ‖p‖ := by
  obtain ⟨K,S,hS,hk⟩ := (D.longitudinal_an v).contDiffAt.exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [eventually_mem_set.mpr hS] with p hp
  simpa [(D.still_zero hz).1,Real.norm_eq_abs] using
    lipschitzOnWith_iff_norm_sub_le.mp hk hp (mem_of_mem_nhds hS)

lemma Outer.tuple (ha : Outer k C A H) : one.Tuple (fun t => ((A t,t,Singular.height H t):Space)) :=
  (one.tuple_scalar ha.known).prod ((one.tuple_scalar identity).prod
    (one.tuple_scalar (one.mul identity ha.finite.known)))

lemma slow_density (ha : Outer k C A H) (hc : 0 < c)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), c/2*A t^k ≤ D.across v (A t,t,Singular.height H t)) :
    Density (D.slowCost v A H) := by
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ D.slowCost v A H t := by
    filter_upwards [ha.pos,hf,self_mem_nhdsWithin] with t ht he hh
    exact div_nonneg (le_of_lt hh) ((by positivity : 0 < c/2*A t^k).le.trans he)
  have hl := ha.small.div_const (c/2)
  rw [zero_div] at hl
  refine ⟨one.div identity (ha.tuple.call ha.triple (D.across_an v)),squeeze_zero' hp ?_ hl,hp⟩
  filter_upwards [ha.pos,hf,self_mem_nhdsWithin] with t ht he hh
  refine (div_le_div_of_nonneg_left (le_of_lt hh) (by positivity) he).trans_eq ?_
  ring

lemma fast_density (hz : X.velocity v 0 = 0) (hk : 0 < k) (ha : Outer k C A H)
    (hs : Density (D.slowCost v A H)) : Density (D.fastCost v A H) := by
  have hx := ha.tuple.call ha.triple (D.longitudinal_an v)
  have he := (ha.target_known D).call (D.target_limit ha.close₀ ha.finite)
    (rate_analytic X i D.Y.time)
  have hv := (rate_analytic X i D.Y.time).continuousAt.tendsto.comp
    (D.target_limit ha.close₀ ha.finite)
  have hh := (D.longitudinal_an v).continuousAt.tendsto.comp ha.triple
  refine ⟨one.div (one.sub ha.germ.euler.1.known (one.mul hs.known hx)) he,?_,?_⟩
  · simpa only [zero_mul,sub_zero,zero_div] using!
      (ha.germ.euler.2.sub (hs.zero.mul hh)).div hv D.fast.ne'
  obtain ⟨a,h₀,hl⟩ := ha.log_lower
  obtain ⟨K,hK,hh⟩ := D.long_bound hz
  have ht := hs.zero.mul_const K
  rw [zero_mul] at ht
  filter_upwards [hl,ha.pos,ht.eventually_lt_const h₀,hs.positive,ha.scale_bound hk,
    ha.triple.eventually hh,hv.eventually_const_lt D.fast] with t hl hp ht hs hb hh he
  apply div_nonneg _ he.le
  apply sub_nonneg.mpr
  have hy := (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hb hK))
  exact (mul_le_mul_of_nonneg_left hy hs).trans (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht.le hp.le).trans hl.le)

end Channel
end MonotoneChart
end STLC3
