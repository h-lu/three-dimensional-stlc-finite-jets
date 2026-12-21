/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Estimates
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Carathéodory flow on short intervals

The fixed point is taken on a closed ball of continuous curves. The anchor can
be at either end or in the interior. Time continuity of the velocity is never
used. We retain witnesses on the whole real line for the a.e. derivative.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

open intervalIntegral
variable {T s t : ℝ}

lemma subinterval {f : ℝ → State} (hf : IntervalIntegrable f volume 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : IntervalIntegrable f volume s t :=
  hf.mono_set ((uIcc_subset_Icc hs ht).trans Icc_subset_uIcc)

lemma primitive_lipschitz {f : ℝ → State} (x : State) (hs : s ∈ Icc 0 T)
    (hf : IntervalIntegrable f volume 0 T) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r ∈ Icc 0 T, ‖f r‖ ≤ M) :
    LipschitzOnWith ⟨M, hM⟩ (fun t => x + ∫ r in s..t, f r) (Icc 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht w hw
  rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub,
    integral_interval_sub_left (subinterval hf hs ht) (subinterval hf hs hw)]
  exact norm_integral_le_of_norm_le_const
    (fun r hr => hb r (uIcc_subset_Icc hw ht (uIoc_subset_uIcc hr)))

namespace System
variable {m : ℕ} {X : System m} {u : Control m} {a : State}

namespace Region

private abbrev Curves (B : Region X) (T : ℝ) :=
  ↥(closedBall (0 : C(Icc 0 T, State)) B.r)

variable (B : Region X) (hT : 0 ≤ T)

private def path (p : B.Curves T) : ℝ → State := IccExtend hT p.val

private lemma path_bound (p : B.Curves T) (r : ℝ) :
    ‖B.path hT p r‖ ≤ B.r :=
  (p.val.norm_coe_le_norm (projIcc 0 T hT r)).trans (by simpa only [mem_closedBall, dist_zero_right] using p.property)

private def slope (u : Control m) (p : B.Curves T) (r : ℝ) : State :=
  X.velocity (u r) (B.path hT p r)

private lemma slope_int (hu : Admissible u T) (p : B.Curves T) :
    IntervalIntegrable (B.slope hT u p) volume 0 T :=
  B.integrable hT hu (p.val.continuous.comp continuous_projIcc).continuousOn
    (fun r _ => B.path_bound hT p r)

private lemma slope_bound (hu : Admissible u T) (p : B.Curves T) (r : ℝ) (hr : r ∈ Icc 0 T) :
    ‖B.slope hT u p r‖ ≤ B.M :=
  B.speed (hu.2 r hr) (B.path_bound hT p r)

private def nextPath (u : Control m) (s : ℝ) (a : State) (p : B.Curves T) (r : ℝ) : State :=
  a + ∫ z in s..r, B.slope hT u p z

private lemma next_lip (hu : Admissible u T) (hs : s ∈ Icc 0 T) (a : State)
    (p : B.Curves T) :
    LipschitzOnWith ⟨B.M, B.Mpos.le⟩ (B.nextPath hT u s a p) (Icc 0 T) :=
  primitive_lipschitz a hs (B.slope_int hT hu p) B.Mpos.le (B.slope_bound hT hu p)

private lemma next_bound (hu : Admissible u T) (hs : s ∈ Icc 0 T)
    (ha : ‖a‖ + B.M * T ≤ B.r) (p : B.Curves T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖B.nextPath hT u s a p t‖ ≤ B.r := by
  have h : ‖∫ z in s..t, B.slope hT u p z‖ ≤ B.M * |t - s| :=
    norm_integral_le_of_norm_le_const
      (fun z hz => B.slope_bound hT hu p z (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hz)))
  exact (norm_add_le _ _).trans ((add_le_add le_rfl
    (h.trans (mul_le_mul_of_nonneg_left (abs_sub_le_duration hs ht) B.Mpos.le))).trans ha)

private def picard (hu : Admissible u T) (hs : s ∈ Icc 0 T) (ha : ‖a‖ + B.M * T ≤ B.r)
    (p : B.Curves T) : B.Curves T :=
  ⟨⟨_, (B.next_lip hT hu hs a p).continuousOn.domRestrict⟩, by
    rw [mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ B.rpos.le]
    exact fun t => B.next_bound hT hu hs ha p t t.property⟩

private lemma picard_contracts (hu : Admissible u T) (hs : s ∈ Icc 0 T)
    (ha : ‖a‖ + B.M * T ≤ B.r) (hk : B.K * T ≤ 1 / 2) :
    ContractingWith (1 / 2) (B.picard hT hu hs ha) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ContinuousMap.norm_le _ (by positivity)]
  intro t
  change ‖B.nextPath hT u s a p t - B.nextPath hT u s a q t‖ ≤ _
  unfold nextPath
  rw [add_sub_add_left_eq_sub,
    ← integral_sub (subinterval (B.slope_int hT hu p) hs t.property)
      (subinterval (B.slope_int hT hu q) hs t.property)]
  have hdiff : ∀ z ∈ uIoc s (t : ℝ),
      ‖B.slope hT u p z - B.slope hT u q z‖ ≤ B.K * ‖p.val - q.val‖ := by
    intro z hz
    have hz' := uIcc_subset_Icc hs t.property (uIoc_subset_uIcc hz)
    apply (B.lip (hu.2 z hz') (B.path_bound hT p z) (B.path_bound hT q z)).trans
    exact mul_le_mul_of_nonneg_left
      ((p.val - q.val).norm_coe_le_norm (projIcc 0 T hT z)) B.Kpos.le
  refine (norm_integral_le_of_norm_le_const hdiff).trans ?_
  have hk' := (mul_le_mul_of_nonneg_left (abs_sub_le_duration hs t.property) B.Kpos.le).trans hk
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using hk') (norm_nonneg _)


/-- The prescribed state may be at *any* reference time. This does not reverse
the control or require a measurable-selection theorem. -/
theorem solve_at (hu : Admissible u T) (hs : s ∈ Icc 0 T) (ha : ‖a‖ + B.M * T ≤ B.r)
    (hk : B.K * T ≤ 1 / 2) :
    ∃ q, X.Solves u (q 0) T q ∧ q s = a ∧ ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r := by
  have h0 := hs.1.trans hs.2
  let : Nonempty (B.Curves T) := ⟨⟨0, mem_closedBall_self B.rpos.le⟩⟩
  let : IsClosed (closedBall (0 : C(Icc 0 T, State)) B.r) := isClosed_closedBall
  have hcon := B.picard_contracts h0 hu hs ha hk
  let p := ContractingWith.fixedPoint _ hcon
  have hfix : B.picard h0 hu hs ha p = p := hcon.fixedPoint_isFixedPt
  let q := B.nextPath h0 u s a p
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : q t = B.path h0 p t := by
    rw [path, IccExtend_of_mem _ _ ht]
    exact congrArg (fun z : B.Curves T => z.val ⟨t, ht⟩) hfix
  refine ⟨q, ⟨rfl, ?_, ?_⟩, by simp [q, nextPath], B.next_bound h0 hu hs ha p⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨B.M, B.Mpos.le⟩)
    rw [uIcc_of_le h0]
    exact B.next_lip h0 hu hs a p
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(B.slope_int h0 hu p).ae_hasDerivAt_integral] with t ht hmem
    rw [he t hmem]
    exact (ht (Icc_subset_uIcc hmem) s (Icc_subset_uIcc hs)).const_add a

theorem solve (hT : 0 ≤ T) (hu : Admissible u T) (ha : ‖a‖ + B.M * T ≤ B.r)
    (hk : B.K * T ≤ 1 / 2) : ∃ q, X.Solves u a T q ∧ ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r := by
  obtain ⟨q, hq, h, hb⟩ := B.solve_at hu (left_mem_Icc.mpr hT) ha hk
  exact ⟨q, h ▸ hq, hb⟩

theorem solve_back (hT : 0 ≤ T) (hu : Admissible u T) (ha : ‖a‖ + B.M * T ≤ B.r)
    (hk : B.K * T ≤ 1 / 2) :
    ∃ q, X.Solves u (q 0) T q ∧ q T = a ∧ ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r :=
  B.solve_at hu (right_mem_Icc.mpr hT) ha hk

theorem unique (hu : Admissible u T) (ha : ‖a‖ + B.M * T < B.r) (hk : B.K * T ≤ 1 / 2)
    {q p : ℝ → State} (hq : X.Solves u a T q) (hp : X.Solves u a T p) :
    EqOn q p (Icc 0 T) := by
  intro t ht
  have h := hq.compare hp B hu hk (fun r hr => (hq.stays B hu ha r hr).le)
    (fun r hr => (hp.stays B hu ha r hr).le)
    (D := 0) le_rfl (fun _ _ => by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [hq.initial, hp.initial, sub_eq_zero] using h

/-- A single horizon independent of the signal and the point in the half-ball. -/
def horizon : ℝ := min (B.r / 2 / B.M) ((1 / 2) / B.K)

lemma horizon_pos : 0 < B.horizon := by
  have := B.rpos
  have := B.Mpos
  have := B.Kpos
  unfold horizon
  positivity

lemma short_speed (ht : T < B.horizon) : B.M * T < B.r / 2 := by
  rw [mul_comm]
  exact (lt_div_iff₀ B.Mpos).mp (lt_of_lt_of_le ht (min_le_left _ _))

lemma short_lip (ht : T < B.horizon) : B.K * T ≤ 1 / 2 := by
  rw [mul_comm]
  exact ((lt_div_iff₀ B.Kpos).mp (lt_of_lt_of_le ht (min_le_right _ _))).le

lemma short (ht : T < B.horizon) (ha : ‖a‖ ≤ B.r / 2) : ‖a‖ + B.M * T < B.r := by
  linarith [B.short_speed ht]

theorem uniform_flow (hT : 0 ≤ T) (ht : T < B.horizon) (hu : Admissible u T)
    (ha : ‖a‖ ≤ B.r / 2) :
    ∃ q, X.Solves u a T q ∧
      (∀ r ∈ Icc 0 T, ‖q r - a‖ ≤ B.M * r) ∧
      ∀ p, X.Solves u a T p → EqOn q p (Icc 0 T) := by
  obtain ⟨q, hq, _⟩ := B.solve hT hu (B.short ht ha).le (B.short_lip ht)
  exact ⟨q, hq, fun _ hr => hq.displacement B hu (B.short ht ha) hr,
    fun _ hp => B.unique hu (B.short ht ha) (B.short_lip ht) hq hp⟩

end Region

/-- Integral identity for every pair of times, including the reversed order. -/
theorem Solves.integral {q : ℝ → State} (hq : X.Solves u a T q) (B : Region X)
    (hu : Admissible u T) (hb : ∀ z ∈ Icc 0 T, ‖q z‖ ≤ B.r)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    q t - q s = ∫ r in s..t, X.velocity (u r) (q r) := by
  have hT := hs.1.trans hs.2
  let v := fun r => X.velocity (u r) (q r)
  let F := fun z => (0 : State) + ∫ r in s..z, v r
  have hv : IntervalIntegrable v volume 0 T := B.integrable hT hu hq.continuousOn hb
  have hF : AbsolutelyContinuousOnInterval F 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨B.M, B.Mpos.le⟩)
    rw [uIcc_of_le hT]
    exact primitive_lipschitz 0 hs hv B.Mpos.le (fun r hr => B.speed (hu.2 r hr) (hb r hr))
  have hz : ‖(q - F) t - (q - F) s‖ ≤ 0 * |t - s| := by
    refine ac_step (hq.ac.sub hF) ?_ hs ht
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hq.equation,
      hv.ae_hasDerivAt_integral] with r hr hv' hmem
    have hd : HasDerivAt F (v r) r :=
      (hv' (Icc_subset_uIcc hmem) s (Icc_subset_uIcc hs)).const_add _
    exact ⟨_, (hr hmem).sub hd, by simp [v]⟩
  rw [zero_mul] at hz
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  simp only [Pi.sub_apply, F, zero_add, integral_same, sub_zero] at he
  rw [sub_eq_iff_eq_add] at he
  exact sub_eq_iff_eq_add'.mpr he

/-- Equation (2.4) at the level of increments. The estimate works in reverse
as well, with the difference at the anchor time on the right. -/
theorem Solves.flow_increment {b : State} {q p : ℝ → State}
    (hq : X.Solves u a T q) (hp : X.Solves u b T p) (B : Region X)
    (hu : Admissible u T) (hk : B.K * T ≤ 1 / 2)
    (hqB : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r) (hpB : ∀ r ∈ Icc 0 T, ‖p r‖ ≤ B.r)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖(q t - p t) - (q s - p s)‖ ≤ B.K * (2 * ‖q s - p s‖) * |t - s| := by
  refine ac_step (hq.ac.sub hp.ac) ?_ hs ht
  filter_upwards [hq.equation, hp.equation, ae_restrict_mem measurableSet_Icc] with r hr hr' hrt
  refine ⟨_, hr.sub hr', (B.lip (hu.2 r hrt) (hqB r hrt) (hpB r hrt)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ B.Kpos.le
  simpa using hq.compare hp B hu hk hqB hpB (D := 0) le_rfl (by simp) hs hrt

end System
end STLC3
