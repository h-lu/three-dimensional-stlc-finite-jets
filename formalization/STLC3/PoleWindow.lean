/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularShadow
public import STLC3.BandLemma
public import STLC3.Division
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average



variable {d N k : ℕ} {C t r u v : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}

open Tame Tame.Radius RayHeight
variable {A V U : ℝ × ℝ → ℝ} {j : ℚ} {e : ℕ}


def Pole (V : ℝ × ℝ → ℝ) (d k : ℕ) :=
  ∃ U : ℝ × ℝ → ℝ, AnalyticAt ℝ U 0 ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
    0 < p.1 → p.1^k * V (p.1^d,p.2) = U p

lemma pole_zero (he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w, |w| ≤ 2 → V (r,w) = 0) :
    Pole V 1 0 := by
  refine ⟨0,analyticAt_const,?_⟩
  rw [eventually_nhdsWithin_iff] at he
  have hh : ∀ᶠ w in 𝓝 (0:ℝ), |w| ≤ 2 :=
    continuousAt_id.abs.eventually_le_const (by norm_num : |id (0:ℝ)| < 2)
  filter_upwards [continuousAt_fst.eventually he,continuousAt_snd.eventually hh] with p hp hw h
  simp [hp h _ hw]

lemma pole_series (h : BandSeries V j) : ∃ d k : ℕ, 0 < d ∧ Pole V d k := by
  obtain ⟨d,k,U,c,hd,_,_,hU,he⟩ := h
  let m := (-k).toNat
  have hm : 0 ≤ (m:ℤ)+k := by unfold m; omega
  refine ⟨d,m,hd,_,((analytic_fst _).fun_pow ((m:ℤ)+k).toNat).fun_mul
    (show AnalyticAt ℝ U 0 from (hU 0).1),?_⟩
  rw [eventually_nhdsWithin_iff] at he
  have hh : ∀ᶠ w in 𝓝 (0:ℝ), |w| ≤ 2 :=
    continuousAt_id.abs.eventually_le_const (by norm_num : |id (0:ℝ)| < 2)
  filter_upwards [continuousAt_fst.eventually he,continuousAt_snd.eventually hh] with p hp hw h
  rw [hp h _ hw,← mul_assoc,← zpow_natCast,← zpow_add₀ h.ne',← zpow_natCast,
    Int.toNat_of_nonneg hm]

lemma Pole.reindex (h : Pole V d k) (he : 0 < e) : Pole V (e*d) (e*k) := by
  obtain ⟨U,hU,hu⟩ := h
  let H := fun p : ℝ × ℝ => (p.1^e,p.2)
  have hH : AnalyticAt ℝ H 0 := ((analytic_fst _).fun_pow _).prod (analytic_snd _)
  have hz : H 0 = 0 := by simp [H,zero_pow he.ne']
  refine ⟨U ∘ H,hU.comp_of_eq hH hz,?_⟩
  have ht := hH.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually hu] with p hp h
  rw [pow_mul,pow_mul]
  exact hp (pow_pos h _)

lemma Pole.remove (h : Pole V d k) (hd : 0 < d)
    (hb : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → |V p| ≤ C) :
    ∃ B : ℝ × ℝ → ℝ, AnalyticAt ℝ B 0 ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
      0 < p.1 → V (p.1^d,p.2) = B p := by
  induction k with
  | zero =>
    obtain ⟨U,hU,he⟩ := h
    exact ⟨U,hU,by simpa using he⟩
  | succ k ih =>
    obtain ⟨U,hU,he⟩ := h
    let H := fun p : ℝ × ℝ => (p.1^d,p.2)
    have ht : Tendsto H (𝓝 (0:ℝ × ℝ)) (𝓝 0) := by
      simpa [H,zero_pow hd.ne',← Prod.zero_eq_mk] using (show ContinuousAt H 0 by unfold H; fun_prop).tendsto
    have hz : ∀ᶠ w in 𝓝 (0:ℝ), U (0,w) = 0 := by
      have hh : ∀ᶠ w in 𝓝 (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ),
          AnalyticAt ℝ U (s,w) ∧ (0 < s → s^(k+1)*V (s^d,w) = U (s,w)) ∧
          (0 < (H (s,w)).1 → |V (H (s,w))| ≤ C) := by
        have hw := (show Tendsto Prod.swap (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ × ℝ)) from
          continuous_swap.continuousAt).eventually
            (hU.eventually_analyticAt.and (he.and (ht.eventually hb)))
        rw [show (0:ℝ × ℝ) = (0,0) from rfl,nhds_prod_eq] at hw
        exact hw.curry
      filter_upwards [hh] with w hw
      have h₀ : Tendsto (fun s => U (s,w)) (𝓝[>] (0:ℝ)) (𝓝 (U (0,w))) :=
        hw.self_of_nhds.1.continuousAt.tendsto.comp
          ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
      apply tendsto_nhds_unique h₀
      have hu := ((tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow (k+1)).mul_const C
      rw [zero_pow (Nat.succ_ne_zero _),zero_mul] at hu
      apply squeeze_zero_norm' _ hu
      filter_upwards [hw.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hp
      change 0 < s at hp
      rw [Real.norm_eq_abs,← hs.2.1 hp,abs_mul,abs_of_pos (pow_pos hp _)]
      exact mul_le_mul_of_nonneg_left (hs.2.2 (pow_pos hp _)) (pow_nonneg hp.le _)
    obtain ⟨g,hg,_,hg'⟩ := Division.first hU hz
    apply ih
    refine ⟨g,hg,?_⟩
    filter_upwards [he,hg'] with p he hg hp
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc,← pow_succ',he hp,hg,smul_eq_mul]

end Singular
end STLC3
