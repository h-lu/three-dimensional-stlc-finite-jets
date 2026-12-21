/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FamilyAt

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Sturm Polynomial

variable {ι : Type*} [Finite ι] {p : ℝ → ℝ[X]} {g : ι → ℝ → ℝ[X]}
    {σ : ι → SignType} {a b : ℝ}

def Sample (p : ℝ[X]) (g : ι → ℝ[X]) (σ : ι → SignType) (a b : ℝ) :=
  p ≠ 0 ∧ ∃ y ∈ Ioo a b, p.eval y = 0 ∧ ∀ i, SignType.sign ((g i).eval y) = σ i

/-- Keep the interval constraints, polynomial equation and all the
signs after a ramified change of time. No prescribed centre for y. -/
theorem sample_curve (hp : Family p) (hg : ∀ i, Family (g i))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), Sample (p t) (fun i => g i t) σ a b) :
    ∃ (n : ℕ) (η : ℝ → ℝ), 0 < n ∧ AnalyticAt ℝ η 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (p (t^n)).eval (η t) = 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), p (t^n) ≠ 0 ∧ η t ∈ Ioo a b ∧
        ∀ i, SignType.sign ((g i (t^n)).eval (η t)) = σ i := by
  classical
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let R := fun t y => y ∈ Ioo a b ∧ (p t).eval y = 0 ∧
    ∀ i, SignType.sign ((g i t).eval y) = σ i
  let y := fun t => Classical.epsilon (R t)
  have hy : ∀ᶠ t in u, R t (y t) :=
    (he.filter_mono hu).mono (fun _ h => Classical.epsilon_spec h.2)
  have hm : Icc a b ∈ (Ultrafilter.map y u : Filter ℝ) := by
    rw [Ultrafilter.coe_map,mem_map]
    exact hy.mono (fun _ ht => Ioo_subset_Icc_self ht.1)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hz
  have htz : Tendsto (fun t => y t - z) u (𝓝 0) := by
    simpa using (show Tendsto y u (𝓝 z) from hz).sub_const z
  have hq := hp.translate (analyticAt_const (v := z))
  have hb := hq.branch (x := id) (l := u) hu htz
    ((he.filter_mono hu).mono (fun _ ht => mt (taylor_eq_zero _ _).mp ht.1))
    (hy.mono (fun t ht => by simpa only [taylor_eval,sub_add_cancel,id] using ht.2.1))
  obtain ⟨n,r,f,hn,hr,hf,_,hr'⟩ := hb
  let η := fun t => f t + z
  have hη : AnalyticAt ℝ η 0 := hf.fun_add analyticAt_const
  have hh : ∀ᶠ t in u, t = (r t)^n ∧ y t = η (r t) := by
    filter_upwards [hr'] with t ht
    exact ⟨ht.1,by simp only [η,← ht.2,sub_add_cancel]⟩
  have ha : AnalyticAt ℝ (fun t : ℝ => t^n) 0 := analyticAt_id.fun_pow _
  refine ⟨n,η,hn,hη,?_,?_⟩
  · have h₁ := (hp.compose ha (zero_pow hn.ne')).evaluation hη
    apply analytic_identity h₁ (analyticAt_const (v := (0:ℝ))) isOpen_Ioi
      (by rw [closure_Ioi]; exact le_rfl)
    have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign ((p (t^n)).eval (η t)) = 0 := by
      apply from_positive hr h₁
      filter_upwards [hy,hh] with t ht ht'
      rw [← ht'.1,← ht'.2]
      exact sign_eq_zero_iff.mpr ht.2.1
    exact eventually_nhdsWithin_iff.mp (h₂.mono (fun _ h => sign_eq_zero_iff.mp h))
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (η t - a) = 1 := by
    apply from_positive hr (hη.fun_sub analyticAt_const)
    filter_upwards [hy,hh] with t ht ht'
    rw [← ht'.2]
    exact sign_pos (sub_pos.mpr ht.1.1)
  have hrb : ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (b - η t) = 1 := by
    apply from_positive hr (analyticAt_const.fun_sub hη)
    filter_upwards [hy,hh] with t ht ht'
    rw [← ht'.2]
    exact sign_pos (sub_pos.mpr ht.1.2)
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, SignType.sign ((g i (t^n)).eval (η t)) = σ i := by
    refine eventually_all.mpr fun i => from_positive hr
      (((hg i).compose ha (zero_pow hn.ne')).evaluation hη) ?_
    filter_upwards [hy,hh] with t ht ht'
    rw [← ht'.1,← ht'.2]
    exact ht.2.2 i
  filter_upwards [(pow_near hn).eventually he,hl,hrb,hs] with t ht h₁ h₂ h₃
  exact ⟨ht.1,⟨sub_pos.mp (sign_eq_one_iff.mp h₁),sub_pos.mp (sign_eq_one_iff.mp h₂)⟩,h₃⟩

end Param
end STLC3
