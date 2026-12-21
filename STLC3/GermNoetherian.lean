/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DivisionIdeal
public import STLC3.CurveSelection
import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm
open Module

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma fg_nonzero [Nontrivial E]
    (ih : ∀ H : Submodule ℝ E, finrank ℝ H < finrank ℝ E → IsNoetherianRing (A H))
    {I : Ideal (A E)} {g : E → ℝ} (hg : AnalyticAt ℝ g 0) (hm : mk hg ∈ I)
    (hne : mk hg ≠ 0) : I.FG := by
  obtain ⟨v,hv,he⟩ := Sturm.regular_axis (ι := Unit) (f := fun _ => g) (fun _ => hg)
  have hr := (he ()).resolve_left (mt mk_zero.mpr hne)
  obtain ⟨L,_,hl⟩ := exists_dual_vector'' ℝ v
  let B : E →L[ℝ] ℝ := ‖v‖⁻¹ • L
  have hb : B v = 1 := by
    change ‖v‖⁻¹ * L v = 1
    rw [hl]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let H := LinearMap.ker B.toLinearMap
  have hn : H ≠ ⊤ := by
    intro ht
    have h : B v = 0 := show v ∈ H by rw [ht]; trivial
    exact one_ne_zero (hb.symm.trans h)
  let := ih H (Submodule.finrank_lt hn)
  let := FiniteDimensional.completeSpace ℝ H
  let U := fun z : H × ℝ => H.subtypeL z.1 + z.2 • v
  have hu : AnalyticAt ℝ U 0 :=
    ((H.subtypeL.analyticAt _).comp (f := Prod.fst) (analytic_fst _)).fun_add
      ((analytic_snd _).fun_smul analyticAt_const)
  let P := ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.toSpanSingleton ℝ v).comp B
  have hP (x : E) : P x ∈ H := by
    change B (x - B x • v) = 0
    rw [map_sub,map_smul,hb,smul_eq_mul,mul_one,sub_self]
  let V := (P.codRestrict H hP).prod B
  exact fg_axis U V hu (V.analyticAt _) (by simp [U]) (map_zero _)
    (fun x => sub_add_cancel x (B x • v)) hg hm (by simpa [U] using hr)

theorem noetherian_step
    (ih : ∀ H : Submodule ℝ E, finrank ℝ H < finrank ℝ E → IsNoetherianRing (A H)) :
    IsNoetherianRing (A E) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases h : I = ⊥
  · rw [h]
    exact Submodule.fg_bot
  obtain ⟨a,ha,hn⟩ := I.ne_bot_iff.mp h
  rcases subsingleton_or_nontrivial E with hs|hs
  · have he : eval a ≠ 0 := by
      intro hh
      apply hn
      rw [← mk_rep a,mk_zero]
      exact Eventually.of_forall fun x => by rw [Subsingleton.elim x 0]; exact hh
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (unit_of_eval he)
    refine ⟨{a},le_antisymm ?_ ?_⟩
    · rw [Finset.coe_singleton]
      exact Submodule.span_le.mpr (singleton_subset_iff.mpr ha)
    intro f _
    have hf : (f*b)*a = f := by rw [mul_assoc,mul_comm b,hb,mul_one]
    rw [← hf]
    exact Submodule.smul_mem _ (f*b) (Submodule.subset_span (Finset.mem_singleton_self a))
  exact fg_nonzero ih (analytic a) (by rwa [mk_rep]) (by rwa [mk_rep])

/-- The ring of real analytic scalar germs at the origin of any
finite-dimensional real normed space is Noetherian. -/
theorem noetherian (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsNoetherianRing (A E) := by
  suffices ∀ n : ℕ, finrank ℝ E < n → IsNoetherianRing (A E) from this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing E with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro hn
    exact noetherian_step (fun H hs => ih H (hs.trans_le (Nat.le_of_lt_succ hn)))

end AnalyticGerm
end STLC3
