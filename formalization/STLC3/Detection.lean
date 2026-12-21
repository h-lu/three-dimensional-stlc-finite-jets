/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma analytic_zero_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f : E → H} (hr : 0 < r) (hf : AnalyticOnNhd ℝ f (ball 0 r))
    (he : ∀ᶠ x in 𝓝 0, f x = 0) : ∀ x ∈ ball 0 r, f x = 0 :=
  fun _ hx => hf.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (convex_ball _ _).isPreconnected (mem_ball_self hr) he hx

namespace System
variable {m k : ℕ} {X : System m} {g : ℝ × State → H}

lemma uniform_word_identity (hg : AnalyticAt ℝ g 0)
    (h : ∀ (w : Word m ℝ), w.Arc → ∀ a : ℝ → State, a 0 = 0 → AnalyticAt ℝ a 0 →
      (∀ᶠ s in 𝓝 (0:ℝ), X.run w s 0 = s^k • a s) → ∀ᶠ s in 𝓝 (0:ℝ), g (s,a s) = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Schedule m, w.Positive () → w.time () = s^(k+1) →
      g (s, (s^k)⁻¹ • X.run w () 0) = 0 := by
  obtain ⟨δ, hδ, he⟩ := X.scaled_endpoints hg k
  obtain ⟨r, hr, hf⟩ := schedule_endpoint (X := X) (E := Unit)
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), s^(k+1) ≤ r :=
    (show ContinuousAt (fun s : ℝ => s^(k+1)) 0 by fun_prop).tendsto.eventually_le_const
      (by simpa using hr)
  filter_upwards [Ioo_mem_nhdsGT hδ, hs.filter_mono nhdsWithin_le_nhds] with s hs' hsr
  intro w hw ht
  have hw₀ : 0 < w.time () := ht.symm ▸ pow_pos hs'.1 _
  let v := (w.play ()).dilate (w.time ())
  obtain ⟨a, ha₀, ha, hrep, hga⟩ := he v
  have heq : ∀ᶠ t in 𝓝 (0:ℝ), X.run (Word.normalized w k) t 0 = t^k • a t := by
    filter_upwards [X.normalized_endpoint hw hw₀ k, ball_mem_nhds (0:ℝ) hδ] with t ht' htδ
    exact ht'.trans (hrep t htδ)
  have hzero := h _ (Word.normalized_arc hw hw₀ k) a ha₀ (ha _ (mem_ball_self hδ)) heq
  have hsδ : s ∈ ball (0:ℝ) δ := by simpa [Real.norm_of_nonneg hs'.1.le] using hs'.2
  have hval : X.run w () 0 = s^k • a s := by
    have hh : X.run w () 0 = X.endpoint v (w.time ()) 0 := hf hw (ht.trans_le hsr)
    rw [ht] at hh
    exact hh.trans (hrep s hsδ)
  rw [hval, inv_smul_smul₀ (pow_ne_zero _ hs'.1.ne')]
  exact analytic_zero_ball hδ hga hzero s hsδ

omit [NormedSpace ℝ H] [CompleteSpace H] in
/-- At a time satisfying the approximation property, a continuous test vanishing
on all fixed-time words vanishes at every actual endpoint where it is continuous. -/
theorem transfer_zero_at {T : ℝ} {f : State → H}
    (ha : ∀ x ∈ X.reachable T, ∀ ε : ℝ, 0 < ε →
      ∃ w : Schedule m, w.Positive () ∧ w.time () = T ∧ ‖X.run w () 0 - x‖ < ε)
    (he : ∀ w : Schedule m, w.Positive () → w.time () = T → f (X.run w () 0) = 0)
    {x : State} (hx : x ∈ X.reachable T) (hf : ContinuousAt f x) : f x = 0 := by
  by_contra hn
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually_ne hn)
  obtain ⟨w, hw, ht, hdist⟩ := ha x hx ε hε
  exact hball _ (show X.run w () 0 ∈ ball x ε by rwa [mem_ball, dist_eq_norm]) (he w hw ht)

lemma STLC.zero_slice (hst : X.STLC) (hX : X.drift 0 = 0) (hg : AnalyticAt ℝ g 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Schedule m, w.Positive () → w.time () = s^(k+1) →
      g (s, (s^k)⁻¹ • X.run w () 0) = 0) :
    ∀ᶠ x in 𝓝 (0 : State), g (0,x) = 0 := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have ht : Tendsto (fun s : ℝ => s^(k+1)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun s : ℝ => s^(k+1)) 0 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_pos (show 0 < s from hs) _
  have hslices : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ Metric.ball (0:State) r, g (s,x) = 0 := by
    filter_upwards [h, ht.eventually (approximate_by_words hX), Ioo_mem_nhdsGT hr] with s he ha hs
    have hs₀ := hs.1
    have hs' : ‖s‖ < r := by rw [Real.norm_of_nonneg hs₀.le]; exact hs.2
    have hgs : AnalyticOnNhd ℝ (fun x => g (s,x)) (Metric.ball 0 r) := by
      intro x hx
      rw [mem_ball, dist_zero_right] at hx
      exact (hr' _ (Response.pair_mem_ball hs' hx)).comp
        (f := fun x => (s,x)) (analyticAt_const.prod analyticAt_id)
    apply analytic_zero_ball hr hgs
    have hm : X.reachable (s^(k+1)) ∈ 𝓝 (0:State) :=
      mem_interior_iff_mem_nhds.mp (stlc_iff_all.mp hst _ (pow_pos hs₀ _))
    have hsm : Tendsto (fun x : State => s^k • x) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun x : State => s^k • x) 0 by fun_prop).tendsto
    filter_upwards [ball_mem_nhds (0:State) hr, hsm.eventually hm] with x hx hreach
    let f := fun y : State => g (s, (s^k)⁻¹ • y)
    have hcont : ContinuousAt f (s^k • x) := by
      have hgc : ContinuousAt (fun z => g (s,z)) ((s^k)⁻¹ • s^k • x) := by
        rw [inv_smul_smul₀ (pow_ne_zero _ hs₀.ne')]
        exact (hgs _ hx).continuousAt
      exact hgc.comp (f := fun y => (s^k)⁻¹ • y) (by fun_prop)
    have hh := transfer_zero_at (f := f) ha he hreach hcont
    simpa [f, inv_smul_smul₀ (pow_ne_zero _ hs₀.ne')] using hh
  filter_upwards [ball_mem_nhds (0:State) hr] with x hx
  have hgc : ContinuousAt (fun s : ℝ => g (s,x)) 0 :=
    (hr' (0,x) (by simpa [Prod.norm_def, (norm_nonneg x)] using hx)).continuousAt.comp
      (f := fun s => (s,x)) (by fun_prop)
  exact tendsto_nhds_unique (hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (tendsto_const_nhds.congr' (hslices.mono fun _ hs => (hs x hx).symm))

/-- An analytic constraint nontrivial on the central slice can be detected
by a single analytic word, after division by any prescribed power. -/
theorem STLC.detect (hst : X.STLC) (hX : X.drift 0 = 0)
    (hg : AnalyticAt ℝ g 0) (hne : ¬∀ᶠ x in 𝓝 (0 : State), g (0,x) = 0) (k : ℕ) :
    ∃ w : Word m ℝ, w.Arc ∧ ∃ a : ℝ → State, a 0 = 0 ∧ AnalyticAt ℝ a 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), X.run w s 0 = s^k • a s) ∧
      ¬∀ᶠ s in 𝓝 (0:ℝ), g (s,a s) = 0 := by
  by_contra! hn
  apply hne
  apply hst.zero_slice (k := k) hX hg
  apply uniform_word_identity hg
  intro w hw a ha₀ ha he
  exact hn w hw a ha₀ ha he

end System
end STLC3
