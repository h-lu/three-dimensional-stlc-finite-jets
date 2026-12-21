/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {X : System m} {B : Region X} {δ T : ℝ} {a b : State}
  {w : Schedule m} {u : Control m} {q : ℝ → State}

/-- Common smallness condition, independent of the number of switches. -/
structure WordRadius (B : Region X) (δ : ℝ) : Prop where
  pos : 0 < δ
  rad : δ < B.r
  hor : δ < B.horizon
  valid : ∀ {w : Schedule m} {a : State}, w.Positive () → w.time () ≤ δ →
    ‖a‖ + B.M*w.time () ≤ δ →
    ∃ q, X.Solves (w.play ()).val a (w.time ()) q ∧
      q (w.time ()) = X.run w () a ∧ ∀ r ∈ Icc 0 (w.time ()), ‖q r‖ ≤ B.r

lemma wordRadius_exists (B : Region X) : ∃ δ, WordRadius B δ := by
  obtain ⟨d, hd, he⟩ := run_solves (E := Unit) B
  let δ := min d (min (B.r/2) (B.horizon/2))
  have hδ : 0 < δ := lt_min hd (lt_min (half_pos B.rpos) (half_pos B.horizon_pos))
  have h₁ : δ ≤ d := min_le_left _ _
  have h₂ : δ < B.r :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self B.rpos)
  have h₃ : δ < B.horizon :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self B.horizon_pos)
  exact ⟨δ, hδ, h₂, h₃, fun h ht ha => he h (ht.trans h₁) (ha.trans h₁)⟩

namespace WordRadius
variable (h : WordRadius B δ)
include h

lemma run_distance (hw : w.Positive ()) (ht : w.time () ≤ δ)
    (ha : ‖a‖ + B.M*w.time () ≤ δ) (hb : ‖b‖ + B.M*w.time () ≤ δ) :
    ‖X.run w () a - X.run w () b‖ ≤ 2 * ‖a-b‖ := by
  obtain ⟨p, hp, he, hpB⟩ := h.valid hw ht ha
  obtain ⟨q, hq, he', hqB⟩ := h.valid hw ht hb
  have hi := hp.compare hq B ((w.play ()).admissible _) (B.short_lip (ht.trans_lt h.hor))
    hpB hqB (D := 0) le_rfl (by simp) (left_mem_Icc.mpr hw.time_nonneg)
    (right_mem_Icc.mpr hw.time_nonneg)
  simpa only [hp.initial, hq.initial, he, he', zero_mul, add_zero] using hi

lemma run_bound (hw : w.Positive ()) (ht : w.time () ≤ δ)
    (ha : ‖a‖ + B.M*w.time () ≤ δ) :
    ‖X.run w () a‖ ≤ ‖a‖ + B.M*w.time () := by
  obtain ⟨p, hp, he, _⟩ := h.valid hw ht ha
  have hi := hp.displacement B ((w.play ()).admissible _) (ha.trans_lt h.rad)
    (right_mem_Icc.mpr hw.time_nonneg)
  rw [← he]
  exact (norm_le_norm_sub_add _ a).trans (by linarith)

lemma frozen (hw : w.Positive ()) (ht : w.time () ≤ δ)
    (ha : ‖a‖ + B.M*w.time () ≤ δ) :
    ‖X.run w () a - a - w.frozen X a‖ ≤ B.K * B.M * w.time ()^2 := by
  obtain ⟨p, hp, he, hpB⟩ := h.valid hw ht ha
  have ha' : ‖a‖ ≤ B.r := (le_add_of_nonneg_right
    (mul_nonneg B.Mpos.le hw.time_nonneg)).trans (ha.trans h.rad.le)
  have hi := hp.frozen B hw.time_nonneg ((w.play ()).admissible _) hpB
  rwa [he, Word.play_integral B ha' hw] at hi

/-- On one interval replace the measurable control by at most one occurrence
of each corner, exactly preserving elapsed time. -/
lemma block (hT : 0 ≤ T) (ht : T ≤ δ) (ha : ‖a‖ + B.M*T ≤ δ)
    (hu : Admissible u T) (hq : X.Solves u a T q) :
    ∃ w : Schedule m, w.Positive () ∧ w.time () = T ∧ w.length = Fintype.card (Label m) ∧
      ‖X.run w () a - q T‖ ≤ 2 * B.K * B.M * T^2 := by
  let w := Word.block (exposure u T)
  have hw : w.Positive () := Word.block_positive (exposure_nonneg hu hT)
  have he : w.time () = T := (Word.block_time _).trans (exposure_sum hu hT)
  refine ⟨w, hw, he, by simp [w, Word.block], ?_⟩
  have hw' := h.frozen hw (he.trans_le ht) (a := a) (by rwa [he])
  have hq' := hq.frozen B hT hu (fun t ht' => (hq.stays B hu (ha.trans_lt h.rad) t ht').le)
  rw [X.exposure_velocity hu hT, ← Word.block_frozen] at hq'
  rw [he] at hw'
  have hsub := (norm_sub_le _ _).trans (add_le_add hw' hq')
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hsub
  exact hsub.trans (by linarith)


/-- The accumulation factor is linear in the number of pieces. At each step
the input error is transported by one entire remaining flow, of Lipschitz
constant at most two. -/
theorem partition {d : ℝ} (hd : 0 ≤ d) {n : ℕ} {u : Signal m} (htime : T = n * d)
    (ht : T ≤ δ) (ha : ‖a‖ + B.M*T ≤ δ) (hq : X.Solves u.val a T q) :
    ∃ w : Schedule m, w.Positive () ∧ w.time () = T ∧ w.length = n * Fintype.card (Label m) ∧
      ‖X.run w () a - q T‖ ≤ n * (4*B.K*B.M*d^2) := by
  induction n generalizing T q u a with
  | zero =>
    have hz : T = 0 := by simpa using htime
    rw [hz] at hq ⊢
    exact ⟨[], by simp [Word.Positive], rfl, by simp, by simp [hq.initial]⟩
  | succ n ih =>
    let r := (n:ℝ)*d
    have hr : 0 ≤ r := by unfold r; positivity
    have he : d+r = T := by rw [htime, Nat.cast_succ]; unfold r; ring
    have hdT : d ∈ Icc 0 T := ⟨hd, by linarith⟩
    have hrT : r ≤ T := by linarith
    have hdδ := hdT.2.trans ht
    have hdB : ‖a‖ + B.M*d ≤ δ :=
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdT.2 B.Mpos.le)) ha
    obtain ⟨w, hw, hw₀, hl, h₁⟩ := h.block hd hdδ hdB (u.admissible _) (hq.restrict hdT)
    have hqb (s) (hs : s ∈ Icc 0 T) := (hq.stays B (u.admissible _) (ha.trans_lt h.rad) s hs).le
    let v : Signal m := ⟨fun t => u (t+d), u.measurable.comp (measurable_id.add_const d),
      fun t => u.cube _⟩
    have hseg : X.Solves v.val (q d) r (fun t => q (t+d)) :=
      hq.segment B (u.admissible _) hqb hd hr he.le (fun _ _ => rfl)
    have hqB : ‖q d‖ + B.M*r ≤ δ := by
      have hi := hq.displacement B (u.admissible _) (ha.trans_lt h.rad) hdT
      rw [← he, mul_add] at ha
      linarith [norm_le_norm_sub_add (q d) a]
    obtain ⟨l, hp, hl₀, hlen, h₂⟩ := ih (T := r) (u := v) rfl (hrT.trans ht) hqB hseg
    have hwB : ‖X.run w () a‖ + B.M*r ≤ δ := by
      have hb := h.run_bound hw (a := a) (by rwa [hw₀]) (by rwa [hw₀])
      rw [hw₀] at hb
      rw [← he, mul_add] at ha
      linarith
    have hi := h.run_distance hp (a := X.run w () a) (b := q d)
      (by rw [hl₀]; exact hrT.trans ht) (by rwa [hl₀]) (by rwa [hl₀])
    refine ⟨w ++ l, Word.positive_append.mpr ⟨hw,hp⟩,
      by rw [Word.time_append, hw₀, hl₀, he], ?_, ?_⟩
    · rw [List.length_append, hl, hlen, Nat.succ_mul, add_comm]
    · rw [run_append, Nat.cast_succ]
      rw [add_comm r, he] at h₂
      exact (norm_sub_le_norm_sub_add_norm_sub _ (X.run l () (q d)) _).trans (by linarith)


lemma partition_bound (hT : 0 ≤ T) (ht : T ≤ δ) (ha : ‖a‖ + B.M*T ≤ δ)
    (hu : Admissible u T) (hq : X.Solves u a T q) {n : ℕ} (hn : 0 < n) :
    ∃ w : Schedule m, w.Positive () ∧ w.time () = T ∧ w.length = n * Fintype.card (Label m) ∧
      ‖X.run w () a - q T‖ ≤ (4*B.K*B.M*T^2)/n := by
  obtain ⟨v, hv⟩ := hu.signal
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨w, hw, he, hl, hi⟩ := h.partition (n := n) (u := v) (div_nonneg hT hn'.le)
    (mul_div_cancel₀ T hn'.ne').symm ht ha (hq.change_control hv)
  refine ⟨w, hw, he, hl, hi.trans ?_⟩
  exact le_of_eq (by field_simp)

lemma approx (hT : 0 ≤ T) (ht : T ≤ δ) (ha : ‖a‖ + B.M*T ≤ δ)
    (hu : Admissible u T) (hq : X.Solves u a T q) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Schedule m, w.Positive () ∧ w.time () = T ∧ ‖X.run w () a - q T‖ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (4*B.K*B.M*T^2/ε))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn
  obtain ⟨w, hw, he, _, hi⟩ := h.partition_bound hT ht ha hu hq (n := n) (by exact_mod_cast h₁)
  refine ⟨w, hw, he, hi.trans_lt ((div_lt_iff₀ h₁).mpr ?_)⟩
  rw [mul_comm ε]
  exact (div_lt_iff₀ hε).mp h₂

end WordRadius

/-- Exact-time density, with no closure assumption on reachable sets. -/
theorem approximate_by_words (hX : X.drift 0 = 0) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ x ∈ X.reachable T, ∀ ε : ℝ, 0 < ε →
      ∃ w : Schedule m, w.Positive () ∧ w.time () = T ∧ ‖X.run w () 0 - x‖ < ε := by
  let B := X.region
  obtain ⟨δ, hδ⟩ := wordRadius_exists B
  filter_upwards [Ioo_mem_nhdsGT hδ.pos, Ioo_mem_nhdsGT (div_pos hδ.pos B.Mpos)] with T ht ht'
  intro x hx ε hε
  obtain ⟨v, f, hf, rfl⟩ := exact_time B hX (ht.2.trans hδ.hor) hx
  apply hδ.approx ht.1.le ht.2.le _ (v.admissible _) hf hε
  rw [norm_zero, zero_add, mul_comm]
  exact ((lt_div_iff₀ B.Mpos).mp ht'.2).le

/-- A uniform closed constraint proved for *all* schedules at one time
also holds at every true endpoint attainable by that time. -/
theorem closed_constraint (hX : X.drift 0 = 0) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ S : Set State, IsClosed S →
      (∀ w : Schedule m, w.Positive () → w.time () = T → X.run w () 0 ∈ S) →
      X.reachable T ⊆ S := by
  filter_upwards [approximate_by_words hX] with T ht
  intro S hc hw x hx
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w, h, he, he'⟩ := ht x hx ε hε
  exact ⟨_, hw w h he, by rw [dist_comm, dist_eq_norm]; exact he'⟩

end System
end STLC3
