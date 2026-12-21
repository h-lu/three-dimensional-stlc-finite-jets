/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Positions Times Param

variable {B D n : ℕ} {d : Fin D} {p y : Fin D → ℕ} {h : Times D}
    {s : ℝ} {L : ℕ} {r : Fin n}

def lag (B : ℕ) (d : Fin D) (p : Fin D → ℕ) (r : Fin n) : ℕ :=
  ∑ k, if d ≤ k then p k * grid B D k.val r.val else 0

def fixedDivisor (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (r : Fin n) :=
  ∏ k, if k < d then reciprocal y k ^ grid B D k.val r.val else 1

def divisor (B : ℕ) (h : Times D) (r : Fin n) := ∏ k, h k ^ grid B D k.val r.val

lemma lag_mono (B : ℕ) (d : Fin D) (p : Fin D → ℕ) : Monotone (lag (n := n) B d p) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  split
  · exact Nat.mul_le_mul_left _ (grid_mono _ _ _ hij)
  exact le_rfl

lemma fixedDivisor_valid (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (r : Fin n) :
    fixedDivisor B d y r ∈ Ioc 0 1 := by
  have hp (k : Fin D) : (if k < d then reciprocal y k ^ grid B D k.val r.val else 1) ∈
      Ioc (0:ℝ) 1 := by
    split
    · have hh := valid_reciprocal y k
      exact ⟨pow_pos hh.1 _,pow_le_one₀ hh.1.le hh.2⟩
    exact ⟨one_pos,le_rfl⟩
  exact ⟨Finset.prod_pos (fun k _ => (hp k).1),
    Finset.prod_le_one₀ (fun k _ => (hp k).1.le) (fun k _ => (hp k).2)⟩

lemma weight_mul (B : ℕ) (h : Times D) (r : Fin n) :
    weight B h r * divisor B h r = floorPrice n h := by
  rw [weight,divisor,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [← pow_add,power,Nat.sub_add_cancel ((grid_le _ _ _ _).trans r.isLt.le)]

lemma floor_le_divisor (B : ℕ) (hh : Valid h) (r : Fin n) :
    floorPrice n h ≤ divisor B h r := by
  apply Finset.prod_le_prod₀ (fun k _ => (pow_pos (hh k).1 _).le)
  exact fun k _ => pow_le_pow_of_le_one (hh k).1.le (hh k).2
    ((grid_le _ _ _ _).trans r.isLt.le)

lemma divisor_at (B : ℕ) (d : Fin D) (y p : Fin D → ℕ) (s : ℝ) (r : Fin n) :
    divisor B (powersAt d y p s) r =
      fixedDivisor B d y r * s ^ lag B d p r := by
  unfold divisor fixedDivisor lag
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k < d
  · simp [powersAt,hk,not_le.mpr hk]
  simp [powersAt,hk,le_of_not_gt hk,pow_mul]

lemma lag_lt (B : ℕ) (d : Fin D) (y p : Fin D → ℕ) (r : Fin n)
    (hs : s ∈ Ioc 0 1) (hh : Valid (powersAt d y p s))
    (hl : s^L < (floorPrice n (powersAt d y p s))^3) :
    3 * lag B d p r < L := by
  have hf := floor_le_divisor B hh r
  rw [divisor_at] at hf
  have hu := hf.trans (mul_le_of_le_one_left (pow_pos hs.1 _).le
    (fixedDivisor_valid _ _ _ _).2)
  have ht := hl.trans_le (pow_le_pow_left₀ (hh.floor_pos _).le hu 3)
  rw [← pow_mul,Nat.mul_comm] at ht
  exact lt_of_not_ge fun h => ht.not_ge (pow_le_pow_of_le_one hs.1.le hs.2 h)

lemma billed (B : ℕ) (d : Fin D) (y p : Fin D → ℕ) (r : Fin n) (θ : Times n)
    {l : ℝ} (hs : 0 < s) (he : l * floorPrice n (powersAt d y p s) = s^L)
    (hl : lag B d p r ≤ L) :
    l * prices B θ (powersAt d y p s) r =
      s^(L-lag B d p r) * ((fixedDivisor B d y r)⁻¹ * θ r) := by
  have hc := (fixedDivisor_valid B d y r).1.ne'
  have hd := (pow_pos hs (lag B d p r)).ne'
  rw [← weight_mul B _ r,divisor_at] at he
  apply mul_right_cancel₀ (mul_ne_zero hc hd)
  rw [prices]
  calc
    _ = θ r * s^L := by rw [← he]; ring
    _ = _ := by
      rw [show s^L = s^(L-lag B d p r) * s^lag B d p r by rw [← pow_add,Nat.sub_add_cancel hl]]
      field_simp

end Hierarchy
end STLC3
