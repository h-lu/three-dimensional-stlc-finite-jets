/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowParameter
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

structure AxisLead (D : Channel F X i) (v : Input m) (k : ℕ) (c e : ℝ) : Prop where
  rest : X.velocity v 0 = 0
  pos : 0 < k
  leading : Leading k (fun r => D.pair v (r,0)) (c,e)
  nonzero : (c,e) ≠ (0,0)

namespace Outer
variable (ha : Outer k C A H)
include ha

lemma scaled {f : Space → ℝ} (hf : AnalyticAt ℝ f 0) (hl : Leading k (f ∘ line) c) :
    Tendsto (fun t => f (report A H t)/A t^k) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨U,hU,hz,he⟩ := order hf hl
  obtain ⟨a,h⟩ := ha.finite.finite
  let V := fun t => (A t,t/A t^k,t/A t^k * H t)
  have ht : Tendsto V (𝓝[>] 0) (𝓝 0) := ha.close₀.prodMk_nhds
    (ha.small.prodMk_nhds (by simpa only [zero_mul] using! ha.small.mul h))
  have hu := hU.continuousAt.tendsto.comp ht
  rw [hz] at hu
  apply hu.congr'
  filter_upwards [ht.eventually he,ha.pos] with t he hp
  have hh : pack k (V t) = report A H t := by
    simp only [pack,V,report,Prod.smul_mk,smul_eq_mul,Singular.height,← mul_assoc,
      mul_div_cancel₀ _ (pow_pos hp k).ne']
  rw [← hh,he]
  exact (mul_div_cancel_left₀ _ (pow_pos hp k).ne').symm

lemma scaled_long (hz : X.velocity v 0 = 0) (hk : 0 < k) (D : Channel F X i) :
    FiniteGerm (fun t => D.longitudinal v (report A H t)/A t) := by
  obtain ⟨K,hK,he⟩ := D.long_bound hz
  apply FiniteGerm.of_bound (C := K)
    (one.div (ha.tuple.call ha.triple (D.longitudinal_an v)) ha.known)
  filter_upwards [ha.pos,ha.scale_bound hk,ha.triple.eventually he] with t hp hh he
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact he.trans (mul_le_mul_of_nonneg_left hh hK)

lemma scaled_rates (h : D.AxisLead v k c e) :
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun t => D.drive v A H t * t / A t^(k+1)) (𝓝[>] 0) (𝓝 (b*c)) ∧
      Tendsto (fun t => D.skew v A H t * t / A t^(k+1)) (𝓝[>] 0) (𝓝 (b*e)) := by
  obtain ⟨b,hb,ht⟩ := log_rate_pos ha.known ha.close
  have hf := ha.scaled (D.across_an v)
    (show Leading k (D.across v ∘ line) c from
      h.leading.clm (A := fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) analyticAt_const)
  have hg := ha.scaled (D.climb_an v)
    (show Leading k (D.climb v ∘ line) e from
      h.leading.clm (A := fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) analyticAt_const)
  obtain ⟨_,hl⟩ := (ha.scaled_long h.rest h.pos D).finite
  obtain ⟨_,hd⟩ := ha.finite.speed_finite.finite
  have hx := hl.mul ha.small
  rw [mul_zero] at hx
  refine ⟨b,hb,?_,?_⟩
  · have hh := (ht.mul hf).sub hx
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [ha.pos,self_mem_nhdsWithin] with t hp hh
    change 0 < t at hh
    rw [drive,pow_succ]
    field_simp
  have hh := (ht.mul hg).sub (hd.mul hx)
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [ha.pos,self_mem_nhdsWithin] with t hp hh
  change 0 < t at hh
  rw [skew,pow_succ]
  field_simp


/-- If the transverse component had zero leading coefficient,
the other projected minor would force the height coefficient
to vanish as well. This uses no change of vertical direction. -/
theorem outward (h : D.AxisLead v k c e) (hg : D.Contest v C A H) :
    D.Outward v k c e := by
  obtain ⟨b,hb,h₁,h₂⟩ := ha.scaled_rates h
  have hp : 0 ≤ b*c := by
    apply ge_of_tendsto h₁
    filter_upwards [hg.forward,ha.pos,self_mem_nhdsWithin] with t ht hp hh
    exact div_nonneg (mul_nonneg ht.le (le_of_lt hh)) (pow_pos hp _).le
  refine ⟨h.rest,h.pos,h.leading,(nonneg_of_mul_nonneg_right hp hb).lt_of_ne ?_⟩
  intro he
  subst c
  obtain ⟨M,hm⟩ := hg.ratio
  have he : |b*e| ≤ M*|b*0| := by
    apply le_of_tendsto_of_tendsto h₂.abs (h₁.abs.const_mul M)
    filter_upwards [hm] with t ht
    rw [abs_div,abs_div,abs_mul,abs_mul,← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
      (abs_nonneg _)
  rw [mul_zero,abs_zero,mul_zero,abs_nonpos_iff] at he
  exact h.nonzero (Prod.ext rfl ((mul_eq_zero.mp he).resolve_left hb.ne'))

end Outer
end Channel
end MonotoneChart
end STLC3
