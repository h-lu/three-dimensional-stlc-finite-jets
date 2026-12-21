/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectAxis
import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Module

universe u
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [SecondCountableTopology A]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma selects_step [Nontrivial E]
    (ih : ∀ S : Submodule ℝ E, finrank ℝ S < finrank ℝ E → Selects A S) : Selects A E := by
  intro ι _ f σ s x U hs h
  have hl := regularize_all (f := f) (x := x) hs (fun p hp => (h p hp).2.1)
  obtain ⟨a,ha⟩ := hl.graph x
  obtain ⟨v,hv,hv'⟩ := axis ha.mem.2
  obtain ⟨L,_,hl⟩ := exists_dual_vector'' ℝ v
  let D : E →L[ℝ] ℝ := ‖v‖⁻¹ • L
  have hd : D v = 1 := by
    change ‖v‖⁻¹ * L v = 1
    rw [hl]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let S := LinearMap.ker D.toLinearMap
  have hn : S ≠ ⊤ := by
    intro hs
    have h : D v = 0 := show v ∈ S by rw [hs]; trivial
    exact one_ne_zero (hd.symm.trans h)
  have hind := ih S (Submodule.finrank_lt hn)
  let := FiniteDimensional.completeSpace ℝ S
  let R := fun z : S × ℝ => x a + (S.subtypeL z.1 + z.2 • v)
  have hr (z : S × ℝ) : AnalyticAt ℝ R z :=
    analyticAt_const.fun_add (((S.subtypeL.analyticAt _).comp (f := Prod.fst)
      (analytic_fst _)).fun_add ((analytic_snd _).fun_smul analyticAt_const))
  let P := ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.toSpanSingleton ℝ v).comp D
  have hP (z : E) : P z ∈ S := by
    change D (z - D z • v) = 0
    rw [map_sub,map_smul,hd,smul_eq_mul,mul_one,sub_self]
  let K := fun z => P.codRestrict S hP (z-x a)
  let Y := fun z => D (z-x a)
  have hk : Continuous K := (P.codRestrict S hP).continuous.comp (continuous_id.sub continuous_const)
  have hy : Continuous Y := D.continuous.comp (continuous_id.sub continuous_const)
  have h₀ : Y (x a) = 0 := by simp [Y]
  have he (t : ℝ) : R (K (x a),t) = x a + t • v := by simp [R,K]
  have hid (z : E) : R (K z,Y z) = z := by
    change x a + (z-x a - D (z-x a) • v + D (z-x a) • v) = z
    rw [sub_add_cancel,add_sub_cancel]
  have H := hind.axis ha hv' (h a ha.mem.1).1 (σ := σ) (fun p hp => (h p hp.1).2.2)
    hr hk hy h₀ he hid
  exact H.imp (fun _ hp => hp.1) Subset.rfl (fun _ ht => ht)

/-- Real analytic selection in finite-dimensional fibres. If a
nonmeagre set of fixed parameters admits witnesses at arbitrarily
small positive times, a common power change of time permits a jointly
analytic selection on a nonmeagre subset. -/
theorem selects (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [SecondCountableTopology A]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Selects A E := by
  suffices ∀ n : ℕ, finrank ℝ E < n → Selects A E from this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing E with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro hn
    rcases subsingleton_or_nontrivial E with h|h
    · exact Selects.trivial
    exact selects_step (fun S hs => ih S (hs.trans_le (Nat.le_of_lt_succ hn)))

end Param
end STLC3
