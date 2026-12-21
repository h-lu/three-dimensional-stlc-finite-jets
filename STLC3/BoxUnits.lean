/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LongCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

/-- Choice of time factor for a fast or slow letter with a possible
additional constraint coming from its transverse order. -/
def baseTime (G : FlowWord κ n) (R : Value tiny) (b : κ) : Value tiny := by
  classical
  exact if G.Y b 0 = 0 then (1 : Value tiny) else R

def boxTime (G : FlowWord κ n) (o : κ → Option ℕ) (R S : Value tiny) (b : κ) :=
  if G.baseTime R b * AxisChoice.size (o b) R ≤ S then G.baseTime R b
    else S / AxisChoice.size (o b) R

lemma slow_base (hb : G.Y b 0 = 0) (R : Value tiny) : G.baseTime R b = 1 := by
  simp [baseTime,hb]

lemma fast_base (hb : G.Y b 0 ≠ 0) (R : Value tiny) : G.baseTime R b = R := by
  simp [baseTime,hb]

structure TimeFactors (G : FlowWord κ n) (o : κ → Option ℕ) (R S : Value tiny)
    (d : κ → Value tiny) : Prop where
  named : ∀ b, Named (d b)
  pos : ∀ b, 0 < d b
  base : ∀ b, d b ≤ G.baseTime R b
  order : ∀ b, d b * AxisChoice.size (o b) R ≤ S
  sharp : ∀ b, d b = G.baseTime R b ∨ d b * AxisChoice.size (o b) R = S

lemma box_factors (G : FlowWord κ n) (o : κ → Option ℕ) (hr : 0 < R) (hs : 0 < S)
    (hn : Named R) (hm : Named S) : G.TimeFactors o R S (G.boxTime o R S) := by
  have hp (b : κ) : 0 < G.baseTime R b ∧ Named (G.baseTime R b) := by
    by_cases hb : G.Y b 0 = 0
    · rw [slow_base hb]; exact ⟨one_pos,Named.unit⟩
    rw [fast_base hb]; exact ⟨hr,hn⟩
  have hx (b : κ) (he : ¬ G.baseTime R b * AxisChoice.size (o b) R ≤ S) :
      0 < AxisChoice.size (o b) R :=
    pos_of_mul_pos_right (hs.trans (lt_of_not_ge he)) (hp b).1.le
  constructor <;> intro b <;> unfold boxTime <;> split
  · exact (hp b).2
  · exact hm.div (hn.axis _)
  · exact (hp b).1
  · exact div_pos hs (hx _ ‹_›)
  · exact le_rfl
  · next he => exact (div_le_iff₀ (hx _ he)).mpr (le_of_not_ge he)
  · assumption
  · next he => exact (div_mul_cancel₀ _ (hx _ he).ne').le
  · exact .inl rfl
  next he => exact .inr (div_mul_cancel₀ _ (hx _ he).ne')

namespace TimeFactors
variable {d : κ → Value tiny} (h : G.TimeFactors o R S d)
include h

lemma ref (hf : G.Fast e o) (hs : 0 < S) : d e = R := by
  rcases h.sharp e with he|he
  · exact he.trans (fast_base hf.reference R)
  rw [hf.axis_order,AxisChoice.size_none,mul_zero] at he
  exact (hs.ne he).elim

lemma upper (hr : R ≲ₐ 1) (b : κ) : d b ≲ₐ 1 := by
  apply (below (h.pos b).le (h.base b)).trans
  by_cases hb : G.Y b 0 = 0
  · rw [slow_base hb]
  rw [fast_base hb]; exact hr

lemma fast (hb : G.Y b 0 ≠ 0) : d b ≲ₐ R := by
  have he := h.base b
  rw [fast_base hb] at he
  exact below (h.pos b).le he

lemma transverse (hr : 0 < R) (b : κ) : d b * AxisChoice.size (o b) R ≲ₐ S :=
  below (mul_nonneg (h.pos _).le (AxisChoice.size_nonneg _ hr.le)) (h.order b)

lemma little {t : Value tiny} (hb : t ≪ₐ G.baseTime R b)
    (ho : t * AxisChoice.size (o b) R ≪ₐ S) (hs : 0 < S) : t ≪ₐ d b := by
  rcases h.sharp b with he|he
  · rwa [he]
  rw [← he] at ho
  exact ho.cancel (right_ne_zero_of_mul (he.trans_ne hs.ne'))

end TimeFactors
end Transport.FlowWord

end STLC3
