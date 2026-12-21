/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Division
open Tame Tame.Radius Singular
variable {f g : Pair → ℝ} {C s r : ℝ} {k n : ℕ}

open RayHeight
variable {T Z U : Pair → ℝ} {H : ℝ → ℝ} {d : ℕ} {p : Pair}

/-- A derivative inequality along each fixed positive first parameter. -/
def Rising (g : Pair → ℝ) (C : ℝ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), g (s,r) ≤ 0 →
    ∃ w, HasDerivAt (fun u => g (u,r)) w s ∧ C*g (s,r) < w

lemma derivative_lower (hs : 0 < s) (hu : s < 1) (hn : 0 < n) (hC : 0 ≤ C)
    {x w : ℝ} (hx : x ≤ 0) (hw : C*x < w) :
    ((n:ℝ)*C)*x < w * ((n:ℝ) * s^(n-1)) := by
  have h₁ : s^(n-1) ≤ 1 := pow_le_one₀ hs.le hu.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n (α := ℝ))
  rw [mul_one] at h₂
  have h₃ := mul_le_mul_of_nonpos_left h₂ (mul_nonpos_of_nonneg_of_nonpos hC hx)
  exact (show (n:ℝ)*C*x ≤ C*x*((n:ℝ)*s^(n-1)) by linarith only [h₃]).trans_lt
    (mul_lt_mul_of_pos_right hw (by positivity))

theorem Rising.fixed (h : Rising g C) (hC : 0 ≤ C) (hn : 0 < n)
    (ha : AnalyticAt ℝ f 0) (hz : ∀ᶠ r in 𝓝 (0:ℝ), f (0,r) = 0)
    (he : ∀ᶠ p in 𝓝 (0:Pair), 0 < p.1 → 0 < p.2 → f p = g (powers n p)) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < g (s,r) := by
  have hh : ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f (s,r) := by
    apply fixed_time (C := (n:ℝ)*C) ha hz
    filter_upwards [ArcFlow.at_axis he.eventually_nhds,ArcFlow.at_axis ha.eventually_analyticAt,
      (Param.pow_near hn).eventually h,Ioo_mem_nhdsGT one_pos] with s he ha hd hs
    filter_upwards [he,ha,(Param.pow_near hn).eventually hd,self_mem_nhdsWithin]
      with r he ha hd hr hf
    have hv : ∀ᶠ u in 𝓝 s, f (u,r) = g (u^n,r^n) := by
      have ht : Tendsto (fun u => (u,r)) (𝓝 s) (𝓝 (s,r)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [ht.eventually he,lt_mem_nhds hs.1] with u hu hp
      exact hu hp hr
    rw [hv.self_of_nhds] at hf ⊢
    obtain ⟨w,hw,hw'⟩ := hd hf
    have hh := (hw.comp s (hasDerivAt_pow n s)).congr_of_eventuallyEq hv
    rw [(dt_spec ha).unique hh]
    exact derivative_lower hs.1 hs.2 hn hC hf hw'
  intro he'
  obtain ⟨s,hs,hn',he,hp⟩ := (hh.and_eventually (((Param.pow_near hn).eventually he').and
    ((ArcFlow.at_axis he).and self_mem_nhdsWithin))).exists
  apply hn'
  filter_upwards [(root_near hn).eventually hs,(root_near hn).eventually he,
    self_mem_nhdsWithin] with r hr he h₀
  rw [he hp (root_pos _ h₀),powers,root_pow hn (le_of_lt h₀)] at hr
  exact hr

theorem fixed_pass (ha : AnalyticAt ℝ U 0) (hu : 0 < U 0)
    (ht : ∀ᶠ p in 𝓝 (0:Pair), T p = p.1 * p.2^k * U p) (hH : FiniteGerm H)
    (hz : AnalyticAt ℝ Z 0) (hz' : ∀ᶠ r in 𝓝 (0:ℝ), Z (0,r) = 0)
    (hC : 0 ≤ C) (h : Rising (fun p => height H (T p) - Z p) C) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), Z (s,r) < height H (T (s,r)) := by
  obtain ⟨n,hn,G,hG,he,hg⟩ := analytic_height ha hu ht hH
  have h₀ : ∀ᶠ r in 𝓝 (0:ℝ), G (0,r) - (Z ∘ powers n) (0,r) = 0 := by
    have hr : Tendsto (fun r : ℝ => r^n) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hn.ne'] using (continuousAt_id (x := (0:ℝ))).tendsto.pow n
    filter_upwards [hr.eventually hz'] with r hs
    simp [he,powers,zero_pow hn.ne',hs]
  have hp := h.fixed hC hn (hG.fun_sub (hz.comp_of_eq (powers_analytic n) (powers_zero hn))) h₀
    (hg.mono fun _ hh hs hr => congrArg (· - _) (hh hs hr).2)
  exact hp.mono fun _ hh => hh.mono fun _ hs => sub_pos.mp hs

end Division
end STLC3
