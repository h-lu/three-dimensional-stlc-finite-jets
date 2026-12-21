/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxCriterion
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

namespace LongSizes
variable (h : G.LongSizes e o R S)
include h

lemma unit [Fintype κ] : ∃ H : Value tiny, Named H ∧ 0 < H ∧ H ≲ₐ 1 ∧ R ≪ₐ H ∧
    (∀ b, H * AxisChoice.size (o b) R ≲ₐ S) ∧ H * G.charge ≲ₐ S := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b => AxisChoice.size (o b) R) ⟨e,Finset.mem_univ _⟩
  let Q := max S (AxisChoice.size (o a) R)
  have hs : S ≤ Q := le_max_left ..
  have hp := lt_of_lt_of_le h.lateral.pos hs
  have ho (b : κ) : AxisChoice.size (o b) R ≲ₐ Q :=
    below (AxisChoice.size_nonneg _ h.horizontal.pos.le)
      ((ha b (Finset.mem_univ _)).trans (le_max_right ..))
  have hc : G.charge ≲ₐ Q := by
    rcases h.price_or_order with he|⟨b,he⟩
    · exact he.trans (below h.lateral.pos.le hs)
    exact he.trans (ho b)
  have he : Named Q ∧ R * Q ≪ₐ S := by
    rcases le_total S (AxisChoice.size (o a) R) with hh|hh
    · unfold Q
      rw [max_eq_right hh]
      exact ⟨h.horizontal.named.axis _,h.all _⟩
    unfold Q
    rw [max_eq_left hh]
    exact ⟨h.lateral.named,h.horizontal.small.bounded _⟩
  have ht {x : Value tiny} (hx : x ≲ₐ Q) : S/Q * x ≲ₐ S := by
    simpa only [div_mul_cancel₀ _ hp.ne'] using hx.mul_left (S/Q)
  exact ⟨_,h.lateral.named.div he.1,div_pos h.lateral.pos hp,
    (below h.lateral.pos.le hs).ratio_bound hp.ne',he.2.into_ratio hp.ne',
    fun b => ht (ho b),ht hc⟩

omit h in
def unitsFor (G : FlowWord κ n) (e : κ) (R S H : Value tiny) : Gauge κ := by
  classical
  exact ⟨e,R,S,H,H,fun b => if G.Y b 0 = 0 then 1 else H⟩

omit h in
lemma slow_unit (hs : G.Y b 0 = 0) : (unitsFor G e R S H).d b = 1 := by
  simp [unitsFor,hs]

omit h in
lemma fast_unit (hf : G.Y b 0 ≠ 0) : (unitsFor G e R S H).d b = H := by
  simp [unitsFor,hf]

lemma fits (hn : Named H) (hp : 0 < H) (hu : H ≲ₐ 1) (hr : R ≪ₐ H)
    (ho : ∀ b, H * AxisChoice.size (o b) R ≲ₐ S) (hc : H * G.charge ≲ₐ S) :
    G.Fits (unitsFor G e R S H) o := by
  refine ⟨h.transverse_data,hn,hn,?_,hp,hp,?_,(le_abs_self _).trans (hr.lt hp).le,hu,
    .inl rfl,fast_unit h.reference,?_,fun _ hb => by rw [fast_unit hb]; exact same H,?_,?_,?_⟩
  · intro b
    by_cases hb : G.Y b 0 = 0
    · rw [slow_unit hb]; exact Named.unit
    rw [fast_unit hb]; exact hn
  · intro b
    by_cases hb : G.Y b 0 = 0
    · rw [slow_unit hb]; exact one_pos
    rw [fast_unit hb]; exact hp
  · intro b
    by_cases hb : G.Y b 0 = 0
    · rw [slow_unit hb]
    rw [fast_unit hb]; exact hu
  · intro b
    by_cases hb : G.Y b 0 = 0
    · rw [slow_unit hb,one_mul]; exact h.low b hb
    rw [fast_unit hb]; exact ho b
  · intro b
    by_cases hb : G.Y b 0 = 0
    · rw [slow_unit hb,one_mul]; exact h.slow_charge hb
    rw [fast_unit hb]; exact hc
  intro i
  by_cases hb : G.Y (G.l i) 0 = 0
  · rw [slow_unit hb]; exact h.length i
  rw [fast_unit hb]; exact (h.fast_time i hb).faint hr

end LongSizes
end Transport.FlowWord

end STLC3
