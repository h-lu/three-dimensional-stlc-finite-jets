/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {M T : Value tiny} {θ : ℝ → ℝ} {d₀ : ℝ → State} {q : ℝ → Times n}

variable {J : Individual C (i x)}

namespace Spare
open FastSector.Spot.Detour
variable (G : Spare i V y x)
    (D₀ : (f.spot C x 1).Detour (f.spot C y 1) (f.spot C z 0) J ρ M)



variable {P : FastSector.Pattern C} (h : (f.spot C x 1).Charged P (i x) false (f.slotCharge x))

include G D₀ h
lemma middle_fee (ha : 0 < J.a) (hc : J.Saving K ρ)
    (hm : f.slotCharge x*C.l₀ (i x) (f.spot C x 1) ≲ₐ M) :
    Slack (f.slotCharge G.q*along tiny D₀.t)
      (scalar tiny J.discount*(f.slotCharge x*C.l₀ (i x) (f.spot C x 1))) M := by
  have hh := f.slot_spread (G.right.trans G.stop)
  have hl : f.slotCharge G.q ≲ₐ f.slotCharge x :=
    below (f.slotCharge_pos _).le (f.slot_mono (G.right.trans G.stop)).le
  have hf := (scalar_size tiny (1/ρ^V.height (i x))).unit_mul (hl.mul_right (C.l₀ (i x) (f.spot C x 1)))
  have ht : f.slotCharge G.q*(scalar tiny (1/ρ^V.height (i x))*C.l₀ (i x) (f.spot C x 1)) ≲ₐ M := by
    rw [mul_left_comm]
    exact hf.trans hm
  apply (Slack.of_error ((D₀.duration.mul_left (f.slotCharge G.q)).error.trans ht)).trans
  apply Slack.of_le
  have hp : 0 < C.l₀ (i x) (f.spot C x 1) := h.positive
  rw [← mul_assoc,← mul_assoc,mul_comm (f.slotCharge G.q)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact (mul_le_mul_of_nonneg_right (scalar_le.mpr hc.fee) (f.slotCharge_pos G.q).le).trans
    (by change scalar tiny J.discount*scalar tiny K*f.slotCharge G.q ≤ _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh.le (scalar_pos.mpr (J.discount_pos ha)).le)

lemma pay_upper (hd : (f.spot C y 1).Basic) (ha : 0 < J.a) (hc : J.Saving K ρ)
    (hx : (f.spot C x 1).x ≪ₐ (f.spot C y 1).x) (hx' : (f.spot C z 0).x ≪ₐ (f.spot C x 1).x)
    (hp : 0 < J.amount (f.spot C x 1))
    (hm : f.slotCharge x*C.l₀ (i x) (f.spot C x 1) ≲ₐ M)
    (ht : f.slotCharge x*(f.spot C y 1).x ≪ₐ M) (hy : f.paid y ≪ₐ M) :
    Slack (along tiny D₀.z+(f.paid y+f.levy (G.swap D₀)))
      (scalar tiny J.discount*(J.amount (f.spot C x 1)+f.slotCharge x*C.l₀ (i x) (f.spot C x 1))) M := by
  have hz := (Slack.of_error D₀.height).trans (Slack.of_le
    (mul_le_mul_of_nonneg_right (scalar_le.mpr hc.size) hp.le) _)
  have hq := G.middle_fee D₀ h ha hc hm
  have hb {u : Fin n} (hu : u < x) : f.slotCharge u ≲ₐ f.slotCharge x :=
    below (f.slotCharge_pos _).le (f.slot_mono hu).le
  have hl := ((hb (G.order.trans G.stop)).mul (first_size ρ hd hx).2).faint ht
  have hr := ((hb G.stop).mul ((D₀.last_size hc.positive h.toBasic hx').2.trans hx.weak)).faint ht
  rw [mul_add]
  apply hz.add
  apply Slack.trans _ hq
  apply Slack.of_error
  unfold swap
  rw [G.cost]
  convert (hy.add hl).add hr using 1
  ring

end Spare
end Hierarchy.Family

end STLC3
