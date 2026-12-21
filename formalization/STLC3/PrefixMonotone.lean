/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HorizontalPrefix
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


open Hinge Param PrefixForm
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ} {j' : Fin n}


section
variable (f : Family B D F i X univ K)

lemma bill_mono : Monotone f.bill := by
  obtain ⟨_,_,hv⟩ := f.speed_bound
  intro j y hj
  apply along_le.mpr
  filter_upwards [f.toll_pos.filter_mono tiny_le,hv.filter_mono tiny_le] with s hp ht
  unfold billAt before
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hh hk <;> try exact le_rfl
  · omega
  exact mul_nonneg (hp.1 k).le (ht k).2.2.1

lemma hat_mono : Monotone f.hat := by
  obtain ⟨_,_,hv⟩ := f.speed_bound
  obtain ⟨_,_,hr⟩ := f.rate_bound
  intro j y hj
  apply along_le.mpr
  filter_upwards [hr.filter_mono tiny_le,hv.filter_mono tiny_le] with s hp ht
  unfold hatAt before
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hh hk <;> try exact le_rfl
  · omega
  exact mul_nonneg (hp k).2.2.1 (ht k).2.2.1

lemma earlier_cost (he : j ≤ j') : f.slotCharge j * f.span j ≲ₐ f.bill j' := by
  obtain ⟨_,_,hv⟩ := f.speed_bound
  refine Slot.limited (C := 2) ?_
  have hn := along_nn.mp (f.bill_nonneg j')
  filter_upwards [f.toll_pos.filter_mono tiny_le,hv.filter_mono tiny_le,hn] with s hp ht hb
  rw [abs_of_nonneg (mul_nonneg (hp.1 j).le (ht j).1),abs_of_nonneg hb]
  have hh : f.toll s j*f.speed s j ≤ f.billAt s j' := by
    have hm := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => if k ≤ j' then f.toll s k*f.speed s k else 0)
      (fun k _ => ite_nonneg (mul_nonneg (hp.1 k).le (ht k).2.2.1) le_rfl)
      (Finset.mem_univ j)
    rwa [ite_eq_left he] at hm
  linarith [mul_le_mul_of_nonneg_left (ht j).2.1 (hp.1 j).le]

end

lemma bill_small (h : f.Realizes P Q b c) (j : Fin n) : f.bill j ≪ₐ f.baseCharge := by
  rw [bill_after]
  exact (Visit.after f j).early h
end Hierarchy.Family

end STLC3
