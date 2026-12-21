/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SampleCurve

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Sturm Polynomial

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [SecondCountableTopology A]
    {s : Set A} {ι : Type*} [Finite ι] {p : A × ℝ → ℝ[X]} {g : ι → A × ℝ → ℝ[X]}
    {σ : ι → SignType} {a b : ℝ}

/-- A common change of time and one jointly analytic choice of the
last coordinate on a nonmeagre subset of parameter values. -/
theorem sample_selection (hs : Large s)
    (h : ∀ x ∈ s, FamilyAt p (x,0) ∧ (∀ i, FamilyAt (g i) (x,0)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Sample (p (x,t)) (fun i => g i (x,t)) σ a b) :
    ∃ (T : Set A) (n : ℕ) (w : A × ℝ → ℝ), T ⊆ s ∧ Large T ∧ 0 < n ∧
      ∀ x ∈ T, AnalyticAt ℝ w (x,0) ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), w (x,t) ∈ Ioo a b ∧
          ∀ i, SignType.sign ((g i (x,t^n)).eval (w (x,t))) = σ i := by
  let P := fun x (n : ℕ) (η : ℝ → ℝ) => 0 < n ∧ AnalyticAt ℝ η 0 ∧
    (∀ᶠ t in 𝓝 (0:ℝ), (p (x,t^n)).eval (η t) = 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), p (x,t^n) ≠ 0 ∧ η t ∈ Ioo a b ∧
      ∀ i, SignType.sign ((g i (x,t^n)).eval (η t)) = σ i
  have hp (x : A) (hx : x ∈ s) : ∃ n : ℕ, ∃ η, P x n η := by
    have hf : AnalyticAt ℝ (fun t : ℝ => (x,t)) 0 := analyticAt_const.prod analyticAt_id
    exact sample_curve (family_iff.mp ((h x hx).1.comp hf rfl))
      (fun i => family_iff.mp (((h x hx).2.1 i).comp hf rfl)) (h x hx).2.2
  obtain ⟨n,hn⟩ := hs.choose (R := fun x n => ∃ η, P x n η) hp
  let S := {x ∈ s | ∃ η, P x n η}
  let u := fun x => Classical.epsilon (P x n)
  have hu (x : A) (hx : x ∈ S) : P x n (u x) := Classical.epsilon_spec hx.2
  obtain ⟨x₀,hx₀⟩ := hn.exists
  have hn' := (hu x₀ hx₀).1
  let f := fun z : Point A => (p (z.1.1,z.1.2^n)).eval z.2
  have hh : Interpolates S u := by
    refine interpolate (f := f) hn ?_
    intro x hx
    have ha : AnalyticAt ℝ (fun z : A × ℝ => (z.1,z.2^n)) (x,0) :=
      (analytic_fst _).prod ((analytic_snd _).fun_pow _)
    refine ⟨((h x hx.1).1.comp ha (by simp [hn'.ne'])).joint _,(hu x hx).2.1,
      (hu x hx).2.2.1,?_⟩
    exact (((hu x hx).2.2.2.mono (fun t ht => poly_germ ht.1 (u x t))).frequently.filter_mono
      nhdsWithin_le_nhds)
  obtain ⟨T,w,hT,hT',hw⟩ := hh
  refine ⟨T,n,w,fun _ hx => (hT hx).1,hT',hn',?_⟩
  intro x hx
  refine ⟨(hw x hx).1,?_⟩
  filter_upwards [((hw x hx).2).filter_mono nhdsWithin_le_nhds,(hu x (hT hx)).2.2.2]
    with t ht he
  rw [ht]
  exact he.2

end Param
end STLC3
