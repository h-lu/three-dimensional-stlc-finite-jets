/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RegularAxis
import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Module

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma selects_step [Nontrivial E]
    (ih : ∀ S : Submodule ℝ E, finrank ℝ S < finrank ℝ E → Selects S) : Selects E := by
  intro ι _ f σ hf he
  obtain ⟨v,hv,hv'⟩ := regular_axis hf
  obtain ⟨L,_,hl⟩ := exists_dual_vector'' ℝ v
  let A : E →L[ℝ] ℝ := ‖v‖⁻¹ • L
  have hav : A v = 1 := by
    change ‖v‖⁻¹ * L v = 1
    rw [hl]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let S := LinearMap.ker A.toLinearMap
  have hn : S ≠ ⊤ := by
    intro hs
    have h : A v = 0 := show v ∈ S by rw [hs]; trivial
    exact one_ne_zero (hav.symm.trans h)
  have hs := ih S (Submodule.finrank_lt hn)
  let := FiniteDimensional.completeSpace ℝ S
  let F := fun z : S × ℝ => S.subtypeL z.1 + z.2 • v
  have hF : AnalyticAt ℝ F 0 :=
    ((S.subtypeL.analyticAt _).comp (f := Prod.fst) (analytic_fst _)).fun_add
      ((analytic_snd _).fun_smul analyticAt_const)
  have hF₀ : F 0 = 0 := by simp [F]
  let g := fun i => f i ∘ F
  have hg (i : ι) : AnalyticAt ℝ (g i) 0 :=
    (show AnalyticAt ℝ (f i) (F 0) by rw [hF₀]; exact hf i).comp hF
  have hr (i : ι) : (∀ᶠ z in 𝓝 0, g i z = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), g i (0,t) = 0 := by
    rcases hv' i with h|h
    · exact Or.inl ((show Tendsto F (𝓝 0) (𝓝 0) by
        simpa only [hF₀] using hF.continuousAt.tendsto).eventually h)
    · exact Or.inr (by simpa only [g,Function.comp_apply,F,map_zero,zero_add] using h)
  let P := ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.toSpanSingleton ℝ v).comp A
  have hP (x : E) : P x ∈ S := by
    change A (x - A x • v) = 0
    rw [map_sub,map_smul,hav,smul_eq_mul,mul_one,sub_self]
  let G := (P.codRestrict S hP).prod A
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by simpa only [map_zero] using G.continuous.tendsto 0
  have hFG (x) : F (G x) = x := sub_add_cancel x (A x • v)
  have hw : ∃ᶠ z in 𝓝 (0:S × ℝ), ∀ i, SignType.sign (g i z) = σ i := by
    apply hG.frequently
    simpa only [g,Function.comp_apply,hFG] using he
  exact (hs.extend hg hr hw).map hF hF₀ (Eventually.of_forall (fun _ h => h))

/-- Real semianalytic curve selection, for a finite simultaneous sign
assignment at a germ. A constant arc is allowed when the origin qualifies. -/
theorem selects (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Selects E := by
  suffices ∀ n : ℕ, finrank ℝ E < n → Selects E from this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing E with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro hn
    rcases subsingleton_or_nontrivial E with h|h
    · intro ι _ f σ _ he
      obtain ⟨x,hx⟩ := he.exists
      rw [Subsingleton.elim x 0] at hx
      exact ⟨fun _ => 0,analyticAt_const,rfl,Eventually.of_forall (fun _ => hx)⟩
    exact selects_step (fun S hs => ih S (hs.trans_le (Nat.le_of_lt_succ hn)))

theorem analytic_arc {ι : Type} [Finite ι] {f : ι → E → ℝ} {σ : ι → SignType}
    (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (he : ∃ᶠ x in 𝓝 (0:E), ∀ i, SignType.sign (f i x) = σ i) :
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, SignType.sign (f i (γ t)) = σ i :=
  selects E ι f σ hf he

end Sturm
end STLC3
