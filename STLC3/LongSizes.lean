/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupRepeated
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

/-- The longitudinal diameter may change order in the group. -/
def SmallDrift (G : FlowWord κ n) (o : κ → Option ℕ) :=
  ∀ b i u, Inside u →
    (G.Y b 0 ≠ 0 → |G.x i u| * AxisChoice.size (o b) |G.x i u| ≪ₐ G.y i u) ∧
    (G.Y b 0 = 0 → AxisChoice.size (o b) |G.x i u| ≲ₐ G.y i u)

structure LongSizes (G : FlowWord κ n) (e : κ) (o : κ → Option ℕ) (R S : Value tiny) : Prop
    extends G.Fast e o, G.Sizes o R S where
  high : ∀ b, G.Y b 0 ≠ 0 → R * AxisChoice.size (o b) R ≪ₐ S
  low : ∀ b, G.Y b 0 = 0 → AxisChoice.size (o b) R ≲ₐ S
  repeated : G.Repeated

lemma Fast.long_sizes (h : G.Fast e o) (hl : G.SmallDrift o) (hf : G.Repeated) :
    ∃ R S, G.LongSizes e o R S := by
  obtain ⟨R,S,hR,hS⟩ := h.extents
  obtain ⟨i,w,hw,he⟩ := hR.attained
  have hh (b : κ) (hb : G.Y b 0 ≠ 0) : R * AxisChoice.size (o b) R ≪ₐ S := by
    rw [← he]
    exact ((hl b i _ (fixed_inside hw)).1 hb).trans (hS.upper _ _ (fixed_inside hw))
  have hs (b : κ) (hb : G.Y b 0 = 0) : AxisChoice.size (o b) R ≲ₐ S := by
    rw [← he]
    exact ((hl b i _ (fixed_inside hw)).2 hb).trans (hS.upper _ _ (fixed_inside hw))
  refine ⟨R,S,h,⟨hR,hS,?_⟩,hh,hs,hf⟩
  intro j
  by_cases hz : G.Y (G.l j) 0 = 0
  · exact ((h.length j).bounded _).trans (hs _ hz)
  exact ((h.fast_duration j hz (hR.upper _ _ left_in) (hR.upper _ _ right_in)).mul_right _).faint
    (hh _ hz)

namespace LongSizes
variable (h : G.LongSizes e o R S)
include h

lemma all (b : κ) : R * AxisChoice.size (o b) R ≪ₐ S := by
  by_cases hz : G.Y b 0 = 0
  · exact (h.horizontal.small.bounded _).trans (h.low b hz)
  exact h.high b hz

lemma slow_charge (hb : G.Y b 0 = 0) : G.charge ≲ₐ S := by
  obtain ⟨i,rfl⟩ := h.occurs b
  simpa only [one_mul] using h.toFast.charge_from_area h.toSizes i (same 1)
    (by rw [one_mul]; exact h.low _ hb)
    (by rw [one_mul]; exact h.slow_velocity i left_in hb _)

lemma fast_time (i : Fin n) (hi : G.Y (G.l i) 0 ≠ 0) : G.duration i ≲ₐ R :=
  h.fast_duration i hi (h.horizontal.upper _ _ left_in) (h.horizontal.upper _ _ right_in)

lemma price_or_order : G.charge ≲ₐ S ∨ ∃ b, G.charge ≲ₐ AxisChoice.size (o b) R := by
  by_contra! hn
  exact h.toFast.price_gap h.toSizes (smaller hn.1) (fun b => smaller (hn.2 b))
    (fun b hb => hn.1 (h.slow_charge hb)) h.repeated

lemma early : R * G.charge ≪ₐ S := by
  rcases h.price_or_order with he|⟨b,he⟩
  · exact (h.horizontal.small.bounded _).trans he
  exact (he.mul_left _).faint (h.all b)

lemma cost_small (i : Fin n) : G.duration i * G.charge ≪ₐ S := by
  by_cases hz : G.Y (G.l i) 0 = 0
  · exact ((h.length i).bounded _).trans (h.slow_charge hz)
  exact ((h.fast_time i hz).mul_right _).faint h.early

lemma variation (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    G.y i u - G.y j v ≪ₐ S :=
  h.toFast.width_travel h.toSizes h.cost_small i j hu hv

end LongSizes
end Transport.FlowWord

end STLC3
