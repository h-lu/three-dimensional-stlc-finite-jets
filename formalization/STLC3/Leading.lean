/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticInverse
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Asymptotics

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An analytic factorization with specified coefficient, which may vanish. -/
def Leading (k : ℕ) (f : ℝ → E) (v : E) : Prop :=
  ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧ g 0 = v ∧ ∀ᶠ s in 𝓝 0, f s = s^k • g s

namespace Leading
variable {f g : ℝ → E} {v w : E} {k n : ℕ}

lemma zero (k : ℕ) : Leading k (fun _ => (0:E)) 0 :=
  ⟨fun _ => 0, analyticAt_const, rfl, Eventually.of_forall (fun _ => (smul_zero _).symm)⟩

lemma analytic (h : Leading k f v) : AnalyticAt ℝ f 0 := by
  obtain ⟨g, hg, _, he⟩ := h
  exact ((analyticAt_id.fun_pow k).fun_smul hg).congr (EventuallyEq.symm he)

lemma at_zero (h : Leading k f v) (hk : 0 < k) : f 0 = 0 := by
  obtain ⟨g, _, _, he⟩ := h
  simpa only [zero_pow hk.ne', zero_smul] using he.self_of_nhds

lemma congr (h : Leading k f v) (he : f =ᶠ[𝓝 0] g) : Leading k g v := by
  obtain ⟨u, hu, hu₀, e⟩ := h
  exact ⟨u, hu, hu₀, he.symm.trans e⟩

lemma of_deriv (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) (hd : HasDerivAt f v 0) :
    Leading 1 f v := by
  refine ⟨dslope f 0, hf.dslope _, (dslope_same _ _).trans hd.deriv, ?_⟩
  exact Eventually.of_forall (fun s => by simpa [h₀] using (sub_smul_dslope f 0 s).symm)

lemma exists_of_nonzero (hf : AnalyticAt ℝ f 0) (hne : ¬∀ᶠ s in 𝓝 0, f s = 0) :
    ∃ k v, v ≠ 0 ∧ Leading k f v := by
  obtain ⟨k, g, hg, hn, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  exact ⟨k, g 0, hn, g, hg, rfl, by simpa only [sub_zero] using he⟩

theorem scaled (h : Leading k f v) :
    Tendsto (fun s => (s^k)⁻¹ • f s) (𝓝[>] (0:ℝ)) (𝓝 v) := by
  obtain ⟨g, hg, rfl, he⟩ := h
  apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
  rw [hs, inv_smul_smul₀ (pow_ne_zero _ (show 0 < s from hs').ne')]

theorem of_scaled (hf : AnalyticAt ℝ f 0)
    (ht : Tendsto (fun s => (s^k)⁻¹ • f s) (𝓝[>] (0:ℝ)) (𝓝 v)) : Leading k f v := by
  induction k generalizing f with
  | zero =>
    have he : Tendsto f (𝓝[>] 0) (𝓝 v) := by simpa using ht
    exact ⟨f, hf, tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he,
      Eventually.of_forall (fun s => by simp)⟩
  | succ k ih =>
    have h₀ : f 0 = 0 := by
      have hlim : Tendsto (fun s : ℝ => s^(k+1)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show ContinuousAt (fun s : ℝ => s^(k+1)) 0 by fun_prop).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      have he := hlim.smul ht
      rw [zero_smul] at he
      apply tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      refine he.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact smul_inv_smul₀ (pow_ne_zero _ (show 0 < t from ht').ne') _
    have hfs (s : ℝ) : f s = s • dslope f 0 s := by
      simpa [h₀] using (sub_smul_dslope f 0 s).symm
    have hds : Tendsto (fun s => (s^k)⁻¹ • dslope f 0 s) (𝓝[>] 0) (𝓝 v) := by
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht'
      rw [hfs, pow_succ', mul_inv_rev, ← smul_smul, inv_smul_smul₀ (show 0 < t from ht').ne']
    obtain ⟨g, hg, hg₀, he⟩ := ih (hf.dslope _) hds
    refine ⟨g, hg, hg₀, ?_⟩
    filter_upwards [he] with s hs
    rw [hfs, hs, pow_succ', mul_smul]


theorem approx (h : Leading k f v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖f s - s^k • v‖ ≤ ε * s^k := by
  obtain ⟨g, hg, rfl, he⟩ := h
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hε)]
    with s hs hs' hh
  have hsk := pow_nonneg (show 0 < s from hs').le k
  rw [hs, ← smul_sub, norm_smul, Real.norm_of_nonneg hsk, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hh.le) hsk

theorem remainder (h : Leading k f v) :
    (fun s => f s - s^k • v) =O[𝓝[>] (0:ℝ)] (fun s => s^(k+1)) := by
  obtain ⟨g, hg, rfl, he⟩ := h
  let C := ‖dslope g 0 0‖ + 1
  have ht := (hg.dslope 0).continuousAt.norm.tendsto.eventually_le_const
    (show ‖dslope g 0 0‖ < C by unfold C; linarith)
  refine IsBigO.of_bound C ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, ht.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hs' h₀
  have hp : 0 < s := h₀
  have he' : g s - g 0 = s • dslope g 0 s := by simpa using (sub_smul_dslope g 0 s).symm
  rw [hs, ← smul_sub, he', smul_smul, ← pow_succ, norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hs' (norm_nonneg _)

/-- For analytic curves the one-sided big-O convention of (2.1) and analytic
division at zero give the same predicate, even for a zero coefficient. -/
theorem iff_remainder (hf : AnalyticAt ℝ f 0) :
    Leading k f v ↔ (fun s => f s - s^k • v) =O[𝓝[>] (0:ℝ)] (fun s => s^(k+1)) := by
  refine ⟨remainder, fun h => of_scaled hf ?_⟩
  obtain ⟨C, _, hc⟩ := h.exists_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), C*s < ε :=
    ((show ContinuousAt (fun s : ℝ => C*s) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa)
  filter_upwards [hc.bound, ht, self_mem_nhdsWithin] with s hs ht' hp
  have hs₀ : 0 < s := hp
  have hk := pow_pos hs₀ k
  have he : (s^k)⁻¹ • f s - v = (s^k)⁻¹ • (f s - s^k • v) := by
    rw [smul_sub, inv_smul_smul₀ hk.ne']
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le, inv_mul_lt_iff₀ hk]
  rw [Real.norm_of_nonneg (pow_pos hs₀ (k+1)).le, pow_succ] at hs
  exact hs.trans_lt (by linarith [mul_lt_mul_of_pos_left ht' hk])


lemma add (hf : Leading k f v) (hg : Leading k g w) :
    Leading k (fun s => f s + g s) (v + w) := by
  obtain ⟨u, hu, rfl, he⟩ := hf
  obtain ⟨b, hb, rfl, he'⟩ := hg
  refine ⟨_, hu.fun_add hb, rfl, ?_⟩
  filter_upwards [he, he'] with s hs hs'
  rw [hs, hs', smul_add]

lemma neg (hf : Leading k f v) : Leading k (fun s => -f s) (-v) := by
  obtain ⟨u, hu, rfl, he⟩ := hf
  refine ⟨_, hu.fun_neg, rfl, ?_⟩
  filter_upwards [he] with s hs
  rw [hs, smul_neg]

lemma sub (hf : Leading k f v) (hg : Leading k g w) :
    Leading k (fun s => f s - g s) (v - w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma clm {A : ℝ → E →L[ℝ] H} (hf : Leading k f v) (ha : AnalyticAt ℝ A 0) :
    Leading k (fun s => A s (f s)) (A 0 v) := by
  obtain ⟨u, hu, rfl, he⟩ := hf
  refine ⟨_, analytic_eval ha hu, rfl, ?_⟩
  filter_upwards [he] with s hs
  rw [hs, map_smul]

lemma smul {a : ℝ → ℝ} {c : ℝ} (ha : Leading n a c) (hf : Leading k f v) :
    Leading (n+k) (fun s => a s • f s) (c • v) := by
  obtain ⟨u, hu, rfl, he⟩ := hf
  obtain ⟨b, hb, rfl, he'⟩ := ha
  refine ⟨_, hb.fun_smul hu, rfl, ?_⟩
  filter_upwards [he, he'] with s hs hs'
  rw [hs, hs', pow_add, smul_eq_mul, smul_smul, smul_smul, mul_right_comm]

lemma mono (hf : Leading k f v) (hn : n < k) : Leading n f 0 := by
  obtain ⟨u, hu, _, he⟩ := hf
  refine ⟨fun s => s^(k-n) • u s, (analyticAt_id.fun_pow _).fun_smul hu,
    by simp [zero_pow (Nat.sub_pos_of_lt hn).ne'], ?_⟩
  filter_upwards [he] with s hs
  rw [hs, smul_smul, ← pow_add, Nat.add_sub_of_le hn.le]

lemma comp {a : ℝ → ℝ} {c : ℝ} (hf : Leading k f v) (ha : Leading n a c) (hn : 0 < n) :
    Leading (n*k) (fun s => f (a s)) (c^k • v) := by
  have h₀ := ha.at_zero hn
  have ha' := ha.analytic
  obtain ⟨u, hu, rfl, he⟩ := hf
  obtain ⟨b, hb, rfl, he'⟩ := ha
  have hua := (show AnalyticAt ℝ u (a 0) by rwa [h₀]).comp ha'
  have ht := ha'.continuousAt.tendsto
  rw [h₀] at ht
  refine ⟨fun s => b s ^ k • u (a s), (hb.fun_pow _).fun_smul hua, by simp [h₀], ?_⟩
  filter_upwards [ht.eventually he, he'] with s hs hs'
  rw [hs, hs', smul_eq_mul, mul_pow, pow_mul, smul_smul]

lemma rescale (hf : Leading k f v) (c : ℝ) (hn : 0 < n) :
    Leading (n*k) (fun s => f (c*s^n)) (c^k • v) :=
  hf.comp ⟨fun _ => c, analyticAt_const, rfl,
    Eventually.of_forall (fun _ => by rw [smul_eq_mul, mul_comm])⟩ hn

lemma reverse (hf : Leading k f v) :
    Leading k (fun s => f (-s)) ((-1:ℝ)^k • v) := by
  simpa using hf.rescale (-1) (n := 1) one_pos

lemma deriv [CompleteSpace E] (hf : Leading (k+1) f v) :
    Leading k (fun s => _root_.deriv f s) ((k+1:ℝ) • v) := by
  obtain ⟨u, hu, rfl, he⟩ := hf
  refine ⟨fun s => (k+1:ℝ) • u s + s • _root_.deriv u s,
    (analyticAt_const.fun_smul hu).fun_add (analyticAt_id.fun_smul hu.deriv), by simp, ?_⟩
  filter_upwards [he.eventually_nhds, hu.eventually_analyticAt] with s hs ha
  have hd := ((hasDerivAt_pow (k+1) s).smul ha.differentiableAt.hasDerivAt).congr_of_eventuallyEq hs
  rw [hd.deriv]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, smul_add,
    smul_smul, mul_comm (k+1:ℝ)]
  exact add_comm _ _


lemma unique (hf : Leading k f v) (hg : Leading k f w) : v = w :=
  tendsto_nhds_unique hf.scaled hg.scaled

lemma order_unique (hf : Leading k f v) (hg : Leading n f w)
    (hv : v ≠ 0) (hw : w ≠ 0) : k = n := by
  rcases lt_trichotomy k n with h|h|h
  · exact (hv (hf.unique (hg.mono h))).elim
  · exact h
  · exact (hw (hg.unique (hf.mono h))).elim

lemma upgrade (hf : Leading k f 0) : ∃ v, Leading (k+1) f v := by
  obtain ⟨u, hu, hu₀, he⟩ := hf
  refine ⟨_, dslope u 0, hu.dslope _, rfl, ?_⟩
  filter_upwards [he] with s hs
  have he' : u s = s • dslope u 0 s := by simpa [hu₀] using (sub_smul_dslope u 0 s).symm
  rw [hs, he', pow_succ, mul_smul]

lemma pos {g : ℝ → ℝ} {c : ℝ} (h : Leading k g c) (hc : 0 < c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s := by
  obtain ⟨u, hu, rfl, he⟩ := h
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hc)]
    with s hs h₀ hu'
  rw [hs, smul_eq_mul]
  exact mul_pos (pow_pos (show 0 < s from h₀) k) hu'

lemma bound (h : Leading k f v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝 (0:ℝ), ‖f s‖ ≤ C * |s|^k := by
  obtain ⟨u, hu, _, he⟩ := h
  refine ⟨‖u 0‖+1, by positivity, ?_⟩
  filter_upwards [he, hu.continuousAt.norm.tendsto.eventually_le_const
    (show ‖u 0‖ < ‖u 0‖+1 by linarith)] with s hs hu'
  rw [hs, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hu' (by positivity)

end Leading
end STLC3
