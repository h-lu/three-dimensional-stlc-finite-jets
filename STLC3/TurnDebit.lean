/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma Slack.adjust (h : Slack x y z) (ha : x-a ≪ₐ z) (hb : y-b ≪ₐ z) : Slack a b z :=
  (Slack.of_error ha.reverse).trans (h.trans (Slack.of_error hb))

lemma Equivalent.charge (h : x ∼ₐ a*u) (ha : a ≲ₐ 1) (ht : w*u ≲ₐ z) :
    w*x ≲ₐ z ∧ w*x-a*(w*u) ≪ₐ z := by
  have he := h.mul_left w
  rw [mul_left_comm] at he
  have hh := (ha.bounded _).trans ht
  exact ⟨he.upper.trans hh,he.error.trans hh⟩

lemma Equivalent.tariff (h : x ∼ₐ a*u) (k : y ∼ₐ b*v) (ha : a ≲ₐ 1) (hb : b ≲ₐ 1)
    (he : u*v*w-c ≪ₐ z) (hc : c ≲ₐ z) :
    x*y*w ≲ₐ z ∧ x*y*w-a*b*c ≪ₐ z := by
  have hh := (h.mul k).mul_right w
  rw [mul_mul_mul_comm a, mul_assoc (a*b)] at hh
  have hs := ha.mul_bound hb
  have hh' := he.weak.add hc
  rw [sub_add_cancel] at hh'
  have hg := (hs.bounded _).trans hh'
  refine ⟨hh.upper.trans hg,(hh.error.trans hg).step ?_⟩
  rw [← mul_sub]
  exact Faint.unit_mul hs he

end Scale

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {y z : Fin n} {M d₁ d₂ : Value tiny} {P : FastSector.Pattern C}
variable {s₁ s₂ a₁ a₂ U : Value tiny} {T : Value tiny} 

theorem Tests.turn_lead (ht : f.Tests j j' 1 s₁ s₂)
    (A : f.Scene b α μ R k) (hj : f.Live j) (hj' : f.Live j') (e : j < j')
    (hs : s₁ ∼ₐ a₁*d₁) (hs' : s₂ ∼ₐ a₂*d₂) (ha : a₁ ≲ₐ 1) (ha' : a₂ ≲ₐ 1)
    (hd : d₁ ≪ₐ 1) (hd' : d₂ ≪ₐ 1)
    (hp : f.slotCharge j*d₁ ≲ₐ M) (hq : f.slotCharge j'*d₂ ≲ₐ M)
    (htw : d₁*d₂*f.twist j j' - U ≪ₐ M) (hu : U ≲ₐ M)
    (hg : d₂*f.interim j j' ≪ₐ M)
    (he : f.slotCharge j ≍ₐ T) (he' : f.slotCharge j' ≍ₐ T) :
    f.bill j ≲ₐ M ∧ Slack (f.hat j + scalar tiny (priceOrder T)*
      (a₁*(f.slotCharge j*d₁)+a₂*(f.slotCharge j'*d₂))) (a₁*a₂*U) M := by
  have hx := hs.upper.faint (Faint.unit_mul ha hd)
  have hy := hs'.upper.faint (Faint.unit_mul ha' hd')
  obtain ⟨h₁,h₂⟩ := hs.charge ha hp
  obtain ⟨h₃,h₄⟩ := hs'.charge ha' hq
  obtain ⟨h₅,h₆⟩ := hs.tariff hs' ha ha' htw hu
  have h₇ := (hs'.upper.mul_right (f.interim j j'))
  rw [mul_assoc] at h₇
  obtain ⟨g⟩ := A.law.rates
  obtain ⟨hc,hh⟩ := ht.turn A.actual g hj hj' e hx hy h₁ h₃ h₅ (h₇.faint (Faint.unit_mul ha' hg))
  rw [g.power_eq,g.power_eq,priceOrder_eq he,priceOrder_eq he',← mul_add] at hh
  refine ⟨hc,hh.adjust ?_ h₆⟩
  rw [add_sub_add_left_eq_sub,← mul_sub,add_sub_add_comm]
  exact Faint.unit_mul (scalar_size _ _) (h₂.add h₄)

end Hierarchy.Family

end STLC3
