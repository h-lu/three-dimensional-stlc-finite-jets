/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} {X : System m} {E : Type*} {a : State} {q : ℝ → State}

/-- A single duration/size threshold certifies the endpoint formula for
**every** finite length. Play uses the original corner controls. -/
theorem run_actual (B : Region X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : Word m E} {x : E} {a : State} {q : ℝ → State},
      w.Positive x → w.time x ≤ δ → ‖a‖ + B.M*w.time x ≤ δ →
      X.Solves (w.play x).val a (w.time x) q → X.run w x a = q (w.time x) := by
  obtain ⟨d, hd, he⟩ := X.evolve_actual
  let δ := min d (B.r/2)
  have hδ : 0 < δ := lt_min hd (half_pos B.rpos)
  have hδd : δ ≤ d := min_le_left _ _
  have hδr : δ < B.r := (min_le_right _ _).trans_lt (half_lt_self B.rpos)
  refine ⟨δ, hδ, ?_⟩
  intro w x
  induction w with
  | nil =>
    intro a q _ _ _ hq
    exact hq.initial.symm
  | cons j w ih =>
    intro a q hn ht ha hq
    obtain ⟨hj, hw⟩ := Word.positive_cons.mp hn
    have hw₀ := hw.time_nonneg
    let u := Word.play (j :: w) x
    let t := Word.time (j :: w) x
    have hu := u.admissible t
    have hs : t = j.2 x + Word.time w x := Word.time_cons
    have h₁ : j.2 x ≤ t := hs.symm ▸ le_add_of_nonneg_right hw₀
    have h₂ : Word.time w x ≤ t := hs.symm ▸ le_add_of_nonneg_left hj
    have hb := ha.trans_lt hδr
    have hqb : ∀ r ∈ Icc 0 t, ‖q r‖ ≤ B.r := fun r hr => (hq.stays B hu hb r hr).le
    have hf : X.Solves (fun _ => corner j.1) a (j.2 x) q :=
      (hq.restrict ⟨hj, h₁⟩).replace (fun _ hr => Word.play_first hr.2.le)
    have ham : ‖a‖ ≤ d := (le_add_of_nonneg_right
      (mul_nonneg B.Mpos.le (hj.trans h₁))).trans (ha.trans hδd)
    have hfirst := he (corner_cube j.1) hj (h₁.trans (ht.trans hδd)) ham hf
    have hrest : X.Solves (Word.play w x).val (q (j.2 x)) (Word.time w x)
        (fun r => q (r + j.2 x)) :=
      hq.segment B hu hqb hj hw₀ hs.ge (fun _ hr => Word.play_rest hr.1)
    have hnext : ‖q (j.2 x)‖ + B.M * Word.time w x ≤ δ := by
      have hs' := hq.displacement B hu hb ⟨hj, h₁⟩
      rw [Word.time_cons] at ha
      linarith [norm_le_norm_sub_add (q (j.2 x)) a]
    rw [run_cons, hfirst, ih hw (h₂.trans ht) hnext hrest, Word.time_cons, add_comm]

theorem run_solves (B : Region X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : Word m E} {x : E} {a : State},
      w.Positive x → w.time x ≤ δ → ‖a‖ + B.M*w.time x ≤ δ →
      ∃ q : ℝ → State, X.Solves (w.play x).val a (w.time x) q ∧
        q (w.time x) = X.run w x a ∧ ∀ s ∈ Icc 0 (w.time x), ‖q s‖ ≤ B.r := by
  obtain ⟨d, hd, he⟩ := run_actual (E := E) B
  refine ⟨min d (min B.r (B.horizon/2)), lt_min hd (lt_min B.rpos (half_pos B.horizon_pos)), ?_⟩
  intro w x a hn ht ha
  obtain ⟨htd, ht'⟩ := le_min_iff.mp ht
  obtain ⟨had, ha'⟩ := le_min_iff.mp ha
  obtain ⟨q, hq, hqb⟩ := B.solve hn.time_nonneg ((w.play x).admissible _)
    (ha'.trans (min_le_left _ _)) (B.short_lip ((ht'.trans (min_le_right _ _)).trans_lt
      (half_lt_self B.horizon_pos)))
  exact ⟨q, hq, (he hn htd had hq).symm, hqb⟩

theorem run_reachable (X : System m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : Word m E} {x : E}, w.Positive x → w.time x ≤ δ →
      X.run w x 0 ∈ X.reachable (w.time x) := by
  let B := X.region
  obtain ⟨d, hd, he⟩ := run_solves (E := E) B
  refine ⟨min d (d / B.M), lt_min hd (div_pos hd B.Mpos), ?_⟩
  intro w x hn ht
  obtain ⟨ht₁, ht₂⟩ := le_min_iff.mp ht
  have ha : ‖(0:State)‖ + B.M*w.time x ≤ d := by
    rw [norm_zero, zero_add, mul_comm]
    exact (le_div_iff₀ B.Mpos).mp ht₂
  obtain ⟨q, hq, hqe, _⟩ := he hn ht₁ ha
  exact ⟨_, hn.time_nonneg, le_rfl, _, _, (w.play x).admissible _, hq, hqe⟩


/-- Truncation at arbitrary order with constants independent of length, word and
choice of nonnegative durations. The initial value can vary simultaneously. -/
theorem run_taylor (X : System m) (n : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {w : Word m E} {x : E} {a : State},
      w.Positive x → w.time x + ‖a‖ ≤ δ →
      ‖X.run w x a - X.response.series.partialSum (n+1)
        (w.time x • ((w.play x).dilate (w.time x)).driver, a) finish‖ ≤
        C * (w.time x + ‖a‖)^(n+1) := by
  let B := X.region
  obtain ⟨d, hd, he⟩ := run_solves (E := E) B
  obtain ⟨C, r, hC, hr, ht⟩ := X.response.signal_taylor n
  have hd' : 0 < 1 + B.M := add_pos one_pos B.Mpos
  refine ⟨C, min r (min d (d/(1+B.M))), hC, lt_min hr (lt_min hd (div_pos hd hd')), ?_⟩
  intro w x a hn h
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  have hs : ‖a‖ + B.M*w.time x ≤ d := by
    linarith [(le_div_iff₀ hd').mp h₄, mul_nonneg B.Mpos.le (norm_nonneg a), hn.time_nonneg]
  obtain ⟨q, hq, hqe, _⟩ := he hn ((le_add_of_nonneg_right (norm_nonneg a)).trans h₃) hs
  have hx := ht hn.time_nonneg h₁ hq finish
  simpa only [show finish.val = 1 from rfl, mul_one, hqe] using hx

end System
end STLC3
