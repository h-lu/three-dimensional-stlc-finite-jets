/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

lemma puiseux_zero : Puiseux (fun _ => 0) :=
  Puiseux.of_known (one.const 0) tendsto_const_nhds rfl

lemma Bracket.span (h : A.Bracket β) : A.Span (fun _ => 0) β := by
  refine ⟨1,one_pos,?_,?_⟩
  · unfold shift
    simpa only [neg_mul,one_mul,zero_add] using h.2.2
  unfold shift
  simpa only [one_mul,zero_add] using h.2.1

/-- Only finite sums occur in the construction. P i is the sum before
the term of order k i. This definition makes no growth assumption
on the increasing rational exponents. -/
structure ContactSequence (A : Study) where
  k : ℕ → ℚ
  c : ℕ → ℝ
  P : ℕ → ℝ → ℝ
  first : 1 < k 0
  strict : StrictMono k
  nonzero : ∀ i, c i ≠ 0
  start : P 0 = fun _ => 0
  step : ∀ i, P (i+1) = shift (P i) (k i) (c i)
  edge : ∀ i, A.Edge (P (i+1)) (k i)

theorem Divided.sequence (h : A.Divided) (ha : A.Valid X) (hb : A.Bracket β) :
    ∃ H : ContactSequence A, β ≤ H.k 0 := by
  let E := {x : (ℝ → ℝ) × ℚ // Puiseux x.1 ∧ 1 < x.2 ∧ A.Span x.1 x.2}
  have advance (x : E) : ∃ y : E, ∃ j : ℚ, ∃ c : ℝ,
      x.val.2 ≤ j ∧ j < y.val.2 ∧ c ≠ 0 ∧ y.val.1 = shift x.val.1 j c ∧ A.Edge y.val.1 j := by
    obtain ⟨hf,hk,hs⟩ := x.property
    obtain ⟨j,hj,c,hc,he⟩ := hs.refine ha hf h (zero_lt_one.trans hk)
    have hj' := hk.trans_le hj
    have hg := shift_puiseux hf (zero_lt_one.trans hj') c
    obtain ⟨l,hl,hs⟩ := he.improve ha hg h (zero_lt_one.trans hj')
    exact ⟨⟨(_,l),hg,hj'.trans hl,hs⟩,j,c,hj,hl,hc,rfl,he⟩
  choose next k c he using advance
  let z : ℕ → E := Nat.rec ⟨(_,β),puiseux_zero,hb.1,hb.span⟩ (fun _ x => next x)
  have hz : β ≤ k (z 0) := (he (z 0)).1
  exact ⟨⟨fun i => k (z i),fun i => c (z i),fun i => (z i).val.1,hb.1.trans_le hz,
    strictMono_nat_of_lt_succ (fun i => (he (z i)).2.1.trans_le (he (z (i+1))).1),
    fun i => (he (z i)).2.2.1,rfl,fun i => (he (z i)).2.2.2.1,fun i => (he (z i)).2.2.2.2⟩,hz⟩

namespace ContactSequence
variable (H : ContactSequence A) (i : ℕ)

lemma gt : 1 < H.k i := H.first.trans_le (H.strict.monotone (Nat.zero_le i))
lemma pos : 0 < H.k i := zero_lt_one.trans (H.gt i)

lemma puiseux : Puiseux (H.P i) := by
  induction i with
  | zero => rw [H.start]; exact puiseux_zero
  | succ i ih => rw [H.step]; exact shift_puiseux ih (H.pos i) _

def U (H : ContactSequence A) (i : ℕ) := shift (H.P i) (H.k i) (H.c i + 1)
def D (H : ContactSequence A) (i : ℕ) := shift (H.P i) (H.k i) (H.c i - 1)

lemma puiseuxU : Puiseux (H.U i) := shift_puiseux (H.puiseux i) (H.pos i) _
lemma puiseuxD : Puiseux (H.D i) := shift_puiseux (H.puiseux i) (H.pos i) _

lemma upper : A.Upper (H.U i) := by
  have hu := (H.edge i 1 one_pos).2
  rwa [H.step,shift_add] at hu

lemma lower : A.Lower (H.D i) := by
  have hl := (H.edge i 1 one_pos).1
  rwa [H.step,shift_add,← sub_eq_add_neg] at hl

lemma gap (r : ℝ) : H.U i r - H.D i r = 2*r^(H.k i:ℝ) := by
  unfold U D shift
  ring

end ContactSequence

end Study
end System
end STLC3
