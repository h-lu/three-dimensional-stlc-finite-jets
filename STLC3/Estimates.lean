/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

section AbsoluteContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b s t M : ℝ}

/-- A bound on the a.e. derivative controls *every* increment of an AC path.
The derivative need not have been specified off a set of full measure. -/
theorem ac_increment (hac : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ r ∂volume.restrict (uIcc a b),
      ∃ v, HasDerivAt f v r ∧ ‖v‖ ≤ M) :
    ‖f b - f a‖ ≤ M * |b - a| := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (f b - f a)
  have h := L.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hi : ‖∫ x in a..b, deriv (L ∘ f) x‖ ≤ M * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [(ae_restrict_iff' measurableSet_uIcc).mp hd] with r hr hr'
    obtain ⟨v, hv, hv'⟩ := hr (uIoc_subset_uIcc hr')
    have hder : HasDerivAt (L ∘ f) (L v) r := L.hasFDerivAt.comp_hasDerivAt r hv
    rw [hder.deriv]
    exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hv')
  rw [h.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, ← map_sub, he,
      Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq, abs_norm] at hi
  exact hi

theorem ac_step (hac : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ r ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt f v r ∧ ‖v‖ ≤ M)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f t - f s‖ ≤ M * |t - s| := by
  have hsub := uIcc_subset_Icc hs ht
  exact ac_increment (hac.mono (hsub.trans Icc_subset_uIcc))
    (ae_mono (Measure.restrict_mono hsub le_rfl) hd)

theorem ac_lipschitz (hac : AbsolutelyContinuousOnInterval f a b)
    (hM : 0 ≤ M) (hd : ∀ᵐ r ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt f v r ∧ ‖v‖ ≤ M) :
    LipschitzOnWith ⟨M, hM⟩ f (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [dist_eq_norm, Real.dist_eq]
  exact ac_step hac hd hs ht

lemma abs_sub_le_duration {T : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |t - s| ≤ T :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ hs.1).trans ht.2, (sub_le_self _ ht.1).trans hs.2⟩

/-- Short-interval estimate in either time direction. Take the maximum on the
*actual* interval, so there is no assumption about an a priori bound for f. -/
theorem ac_comparison {T K D : ℝ} (hc : AbsolutelyContinuousOnInterval f 0 T)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hsmall : K * T ≤ 1 / 2)
    (hd : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      ∃ v, HasDerivAt f v r ∧ ‖v‖ ≤ K * ‖f r‖ + D)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ 2 * (‖f s‖ + D * T) := by
  have hcon : ContinuousOn f (Icc 0 T) := hc.continuousOn.mono Icc_subset_uIcc
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hcon.norm
  have hdz : ‖f z - f s‖ ≤ (K * ‖f z‖ + D) * |z - s| := by
    refine ac_step hc ?_ hs hz
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with r hr hrt
    obtain ⟨v, hv, hb⟩ := hr
    exact ⟨v, hv, hb.trans (add_le_add (mul_le_mul_of_nonneg_left (hmax hrt) hK) le_rfl)⟩
  have hle := hdz.trans (mul_le_mul_of_nonneg_left (abs_sub_le_duration hs hz) (by positivity))
  refine (show ‖f t‖ ≤ ‖f z‖ from hmax ht).trans ?_
  nlinarith [norm_le_norm_sub_add (f z) (f s), mul_le_mul_of_nonneg_right hsmall (norm_nonneg (f z))]

end AbsoluteContinuity

namespace System
variable {m : ℕ} {X : System m} {T : ℝ} {u : Control m} {a : State} {q : ℝ → State}

lemma Solves.continuousOn (hq : X.Solves u a T q) : ContinuousOn q (Icc 0 T) :=
  hq.ac.continuousOn.mono Icc_subset_uIcc

lemma Solves.restrict (hq : X.Solves u a T q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    X.Solves u a t q := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact ⟨hq.initial, hq.ac.mono (by rw [uIcc_of_le ht.1]; exact sub.trans Icc_subset_uIcc),
    ae_mono (Measure.restrict_mono sub le_rfl) hq.equation⟩

lemma Solves.step (hq : X.Solves u a T q) (B : Region X) (hu : Admissible u T)
    (hb : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖q t - q s‖ ≤ B.M * |t - s| := by
  refine ac_step hq.ac ?_ hs ht
  filter_upwards [hq.equation, ae_restrict_mem measurableSet_Icc] with r hr hrt
  exact ⟨_, hr, B.speed (hu.2 r hrt) (hb r hrt)⟩

/-- Exit-time argument. Arbitrary extensions of the germ can never accelerate
a trajectory before it first reaches the boundary of this ball. -/
lemma Solves.stays (hq : X.Solves u a T q) (B : Region X) (hu : Admissible u T)
    (hsmall : ‖a‖ + B.M * T < B.r) : ∀ t ∈ Icc 0 T, ‖q t‖ < B.r := by
  intro t ht
  by_contra! he
  let S := Icc 0 T ∩ (fun z => ‖q z‖) ⁻¹' ({B.r} : Set ℝ)
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hq.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  have ha : ‖q 0‖ ≤ B.r := by
    rw [hq.initial]
    exact (le_add_of_nonneg_right (mul_nonneg B.Mpos.le (ht.1.trans ht.2))).trans hsmall.le
  have sne : S.Nonempty := by
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1
      (hq.restrict ht).continuousOn.norm (show B.r ∈ Icc ‖q 0‖ ‖q t‖ from ⟨ha, he⟩)
    exact ⟨s, Icc_subset_Icc_right ht.2 hs, hs'⟩
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hc.exists_isMinOn sne continuousOn_id
  change ‖q s‖ = B.r at hs'
  have hstay : ∀ w ∈ Icc 0 s, ‖q w‖ ≤ B.r := by
    intro w hw
    by_contra! hw'
    have hwT : w ∈ Icc 0 T := Icc_subset_Icc_right hs.2 hw
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hw.1
      (hq.restrict hwT).continuousOn.norm (show B.r ∈ Icc ‖q 0‖ ‖q w‖ from ⟨ha, hw'.le⟩)
    have hsz : s ≤ z := hmin (show z ∈ S from ⟨Icc_subset_Icc_right hwT.2 hz, hz'⟩)
    have : w = s := le_antisymm hw.2 (hsz.trans hz.2)
    exact (ne_of_gt hw') (this ▸ hs')
  have hstep := (hq.restrict hs).step B (hu.mono hs.2) hstay
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [hq.initial, sub_zero, abs_of_nonneg hs.1] at hstep
  have hMT := mul_le_mul_of_nonneg_left hs.2 B.Mpos.le
  linarith [norm_le_norm_sub_add (q s) a]

lemma Solves.displacement (hq : X.Solves u a T q) (B : Region X) (hu : Admissible u T)
    (hsmall : ‖a‖ + B.M * T < B.r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖q t - a‖ ≤ B.M * t := by
  have h := hq.step B hu (fun z hz => (hq.stays B hu hsmall z hz).le)
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rwa [hq.initial, sub_zero, abs_of_nonneg ht.1] at h

lemma Solves.from_zero {p : ℝ → State} (hp : X.Solves u 0 T p) (B : Region X)
    (hu : Admissible u T) (hsmall : B.M * T < B.r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖p t‖ ≤ B.M * t := by
  simpa using hp.displacement B hu (by simpa using hsmall) ht

/-- Comparing two systems on just the path of the second one, with either a
terminal or an initial constraint. -/
lemma Solves.compare {Y : System m} {b : State} {p : ℝ → State} (hq : X.Solves u a T q)
    (hp : Y.Solves u b T p) (B : Region X) (hu : Admissible u T)
    (hK : B.K * T ≤ 1 / 2) (hqB : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r)
    (hpB : ∀ r ∈ Icc 0 T, ‖p r‖ ≤ B.r)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ r ∈ Icc 0 T, ‖X.velocity (u r) (p r) - Y.velocity (u r) (p r)‖ ≤ D)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖q t - p t‖ ≤ 2 * (‖q s - p s‖ + D * T) := by
  refine ac_comparison (hq.ac.sub hp.ac) B.Kpos.le hD hK ?_ hs ht
  filter_upwards [hq.equation, hp.equation, ae_restrict_mem measurableSet_Icc] with r hr hr' hrt
  refine ⟨_, hr.sub hr', ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (X.velocity (u r) (p r)) _).trans
    (add_le_add (B.lip (hu.2 r hrt) (hqB r hrt) (hpB r hrt)) (hd r hrt))

end System
end STLC3
