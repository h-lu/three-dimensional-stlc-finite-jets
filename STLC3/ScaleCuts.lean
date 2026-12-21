/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeView
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {Ω : Type} {U : Ultrafilter Ω} {x y z : Value U} {σ : ℝ}


def rank (x : Value U) : Bool × Bool := by
  classical
  exact (decide (x ≲ₐ 1),decide (1 ≲ₐ x))

lemma rank_eq : rank x = rank y ↔ (x ≲ₐ 1 ↔ y ≲ₐ 1) ∧ (1 ≲ₐ x ↔ 1 ≲ₐ y) := by
  simp [rank,decide_eq_decide]

def Cuts (x y : Value U) := ∀ c : ℝ, 0 < c → scalar U c < x → scalar U c ≤ y

lemma Cuts.lower (h : Cuts x y) (hx : 0 ≤ x) (hb : 1 ≲ₐ x) : 1 ≲ₐ y := by
  obtain ⟨n,hn⟩ := hb
  rw [abs_one,abs_of_nonneg hx] at hn
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hn) (Nat.cast_nonneg n)
  have hc : scalar U (1/((n:ℝ)+1)) < x := by
    rw [scalar,along_div,along_one,along_add,along_nat,along_one,
      div_lt_iff₀ (by positivity),mul_comm,add_mul,one_mul]
    exact hn.trans_lt (lt_add_of_pos_right _ hp)
  have hr : 0 < 1/((n:ℝ)+1) := by positivity
  exact (scalar_unit U hr).trans (below (scalar_pos.mpr hr).le (h _ hr hc))

lemma Cuts.upper (h : Cuts x y) (hx : 0 ≤ x) (hb : y ≲ₐ 1) : x ≲ₐ 1 := by
  obtain ⟨n,hn⟩ := hb
  rw [abs_one,mul_one] at hn
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hh : x ≤ scalar U ((n:ℝ)+1) := by
    by_contra! he
    have hu := (h _ hp he).trans ((le_abs_self y).trans hn)
    rw [scalar,along_add,along_nat,along_one] at hu
    exact (lt_add_one _).not_ge hu
  exact (below hx hh).trans (scalar_size ..)

lemma Cuts.middle (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Cuts x y) (g : Cuts y z)
    (he : rank x = rank z) : rank x = rank y := by
  obtain ⟨hu,hl⟩ := rank_eq.mp he
  exact rank_eq.mpr ⟨⟨fun a => g.upper hy (hu.mp a),h.upper hx⟩,
    ⟨h.lower hx,fun a => hl.mpr (g.lower hy a)⟩⟩

def Compares (σ : ℝ) (x y : Value U) := ∀ c : ℝ,
  0 ≤ scalar U σ*(x-scalar U c) → 0 ≤ scalar U σ*(y-scalar U c)

lemma Compares.up (hs : 0 < σ) (h : Compares σ x y) : Cuts x y := by
  intro c _ hc
  have hp : 0 < scalar U σ := scalar_pos.mpr hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h c (mul_nonneg hp.le (sub_nonneg.mpr hc.le))) hp)

lemma Compares.down (hs : σ < 0) (h : Compares σ x y) :
    ∀ c, x ≤ scalar U c → y ≤ scalar U c := by
  intro c hc
  have hp : scalar U σ < 0 := along_lt.mpr (Eventually.of_forall fun _ => hs)
  exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (h c
    (mul_nonneg_of_nonpos_of_nonpos hp.le (sub_nonpos.mpr hc))) hp)


lemma Compares.middle (hs : σ ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : Compares σ x y) (g : Compares σ y z) (he : rank x = rank z) :
    rank x = rank y := by
  rcases lt_or_gt_of_ne hs with hn|hp
  · have h₁ : Cuts z y := fun c _ hc => le_of_not_gt fun h' =>
      hc.not_ge (g.down hn c h'.le)
    have h₂ : Cuts y x := fun c _ hc => le_of_not_gt fun h' =>
      hc.not_ge (h.down hn c h'.le)
    exact he.trans (h₁.middle hz hy h₂ he.symm)
  exact (h.up hp).middle hx hy (g.up hp) he

lemma dichotomy (x : Value U) :
    x ≪ₐ 1 ∨ (x ≲ₐ 1 ∧ 1 ≲ₐ x) ∨ 1 ≪ₐ x := by
  by_cases h : x ≲ₐ 1
  · by_cases g : 1 ≲ₐ x
    · exact .inr (.inl ⟨h,g⟩)
    exact .inl (smaller g)
  exact .inr (.inr (smaller h))

lemma rank_faint (h : rank x = rank y) (hx : x ≪ₐ 1) : y ≪ₐ 1 :=
  smaller fun he => hx.not_ge one_ne_zero ((rank_eq.mp h).2.mpr he)

lemma rank_large (h : rank x = rank y) (hx : 1 ≪ₐ x) (hp : x ≠ 0) : 1 ≪ₐ y :=
  smaller fun he => hx.not_ge hp ((rank_eq.mp h).1.mpr he)

end Scale
end STLC3
