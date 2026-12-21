/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerCarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

open FastSector
variable {ν : Power} {σ : ℝ}

variable {C : Finset Power}

variable {h} {d e : Label m} {k : ℕ}

namespace Stable
variable (S : h.Stable V C l r) (hC : H.Includes C) (hb : h.BetweenPowers V C l r)
include S hb


lemma either (hc : Power.nat k ∈ C) :
    (∀ Q, h.Inside l r Q → (V.rad Q)^k ≪ₐ V.width Q) ∨
    (∀ Q, h.Inside l r Q → V.width Q ≪ₐ (V.rad Q)^k) := by
  let P := pointTime f (h.markTime l)
  have hp : h.Inside l r P := S.toWindow.before.inside
  have ht (Q) (hq : h.Inside l r Q) :
      (V.width P ≲ₐ (V.rad P)^k ↔ V.width Q ≲ₐ (V.rad Q)^k) ∧
      ((V.rad P)^k ≲ₐ V.width P ↔ (V.rad Q)^k ≲ₐ V.width Q) := by
    simpa only [Power.nat,pow_one] using S.powers_agree hc hp hq
  by_cases he : V.width P ≲ₐ (V.rad P)^k
  · right
    intro Q hq
    refine smaller fun hn => hb _ hc (S.resonant hc hp ?_)
    have hu := (ht _ hq).2.mpr hn
    constructor <;> simp only [Power.nat,pow_one] <;> assumption
  exact .inl fun Q hq => smaller fun hn => he ((ht _ hq).1.mpr hn)

include hC

lemma classify (hr : AxisChoice.Ready F X) (d : Label m) :
    (∀ Q, h.Inside l r Q → V.Horizontal d Q) ∨
    (∀ Q, h.Inside l r Q → V.Vertical d Q) ∨
    (∀ Q, h.Inside l r Q → V.Slow d Q) := by
  cases ho : V.order d with
  | none =>
    by_cases hz : X.vertex d 0 = 0
    · exact .inr (.inr fun Q _ => ⟨hz,by rw [V.size_inf ho]; exact no_cost _⟩)
    exact .inl fun Q _ => ⟨hz,by rw [V.size_inf ho,mul_zero]; exact no_cost _⟩
  | some k =>
    by_cases hz : X.vertex d 0 = 0
    · rcases S.either hb (hC.low _ _ _ ho (V.slow_order hr ho hz)) with h|h
      · exact .inr (.inr fun Q hq => ⟨hz,by rw [V.size_fin ho]; exact h Q hq⟩)
      exact .inr (.inl fun Q hq => .inr ⟨hz,by rw [V.size_fin ho]; exact h Q hq⟩)
    rcases S.either hb (hC.high _ _ _ ho) with h|h
    · exact .inl fun Q hq => ⟨hz,by rw [V.size_fin ho,← pow_succ']; exact h Q hq⟩
    exact .inr (.inl fun Q hq => .inl ⟨hz,by rw [V.size_fin ho,← pow_succ']; exact h Q hq⟩)

lemma vertical_exists (hr : AxisChoice.Ready F X) (hl : ¬ h.Long V l r) :
    ∃ d ∈ I, ∀ Q, h.Inside l r Q → V.Vertical d Q := by
  unfold Long at hl
  push Not at hl
  obtain ⟨d,hd,Q,hq,he⟩ := hl
  rcases S.classify hC hb hr d with hx|hv|hs
  · obtain ⟨hn,hm⟩ := hx Q hq
    exact (he ⟨fun _ => hm,fun h => (hn h).elim⟩).elim
  · exact ⟨d,hd,hv⟩
  obtain ⟨hn,hm⟩ := hs Q hq
  exact (he ⟨fun h => (h hn).elim,fun _ => hm.weak⟩).elim


lemma narrow {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {n₀ : ℕ}
    (A : f.Scene b α μ R n₀) (hq : h.Inside l r Q) :
    V.width Q ≪ₐ V.rad Q := by
  rcases S.either hb hC.one with h|h
  · have he := h Q hq
    rw [pow_one] at he
    exact (he.not_ge (S.toWindow.width_pos hq).ne' (S.toWindow.width_bound A hq)).elim
  simpa only [pow_one] using h Q hq

end Stable
end Node
end Hierarchy.Family
end STLC3
