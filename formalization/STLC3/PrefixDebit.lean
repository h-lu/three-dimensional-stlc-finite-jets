/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SurfaceKernel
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

def billAt (s : ℝ) := before fun j => f.toll s j * f.speed s j
def hatAt (s : ℝ) := before fun j => f.rate s j * f.speed s j

def bill (j : Fin n) := along tiny (fun s => f.billAt s j)
def hat (j : Fin n) := along tiny (fun s => f.hatAt s j)
def directRate (j : Fin n) := along tiny (fun s => f.rate s j)

lemma bill_after (j : Fin n) : f.bill j = along tiny (Visit.after f j).B₀ := by
  apply along_eq.mpr
  filter_upwards [(Visit.after_speed f j).filter_mono tiny_le] with s hs
  change (∑ k, if k ≤ j then f.toll s k * f.speed s k else 0) =
    ∑ k, f.toll s k * radial (Visit.after f j).pre s k
  apply Finset.sum_congr rfl
  intro k _
  rw [hs k]
  split <;> simp

lemma bill_nonneg (j : Fin n) : 0 ≤ f.bill j := by
  obtain ⟨_,_,hh⟩ := (Visit.after f j).B₀_bounds
  rw [bill_after]
  exact along_nn.mpr ((hh.filter_mono tiny_le).mono fun _ h => h.1)

lemma debit (j : Fin n) : 0 ≤ f.hat j ∧ f.bill j ≍ₐ f.hat j := by
  obtain ⟨C,_,hr⟩ := f.rate_bound
  obtain ⟨_,_,hv⟩ := f.speed_bound
  have he : ∀ᶠ s in tiny, 0 ≤ f.hatAt s j ∧ f.billAt s j ≤ 2*f.hatAt s j ∧
      f.hatAt s j ≤ C*f.billAt s j := by
    filter_upwards [hr.filter_mono tiny_le,hv.filter_mono tiny_le] with s hp ht
    simp only [hatAt,billAt,before,Finset.mul_sum]
    refine ⟨Finset.sum_nonneg fun k _ => ?_,Finset.sum_le_sum fun k _ => ?_,
      Finset.sum_le_sum fun k _ => ?_⟩
    · split
      · exact mul_nonneg (hp k).2.2.1 (ht k).2.2.1
      exact le_rfl
    · split
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hp k).2.1 (ht k).2.2.1
      simp
    split
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp k).2.2.2 (ht k).2.2.1
    simp
  have hn := along_nn.mp (f.bill_nonneg j)
  refine ⟨along_nn.mpr (he.mono fun _ h => h.1),Slot.limited (C := 2) ?_,
    Slot.limited (C := C) ?_⟩
  · filter_upwards [hn,he] with s hs hh
    rw [abs_of_nonneg hs,abs_of_nonneg hh.1]
    exact hh.2.1
  filter_upwards [hn,he] with s hs hh
  rw [abs_of_nonneg hh.1,abs_of_nonneg hs]
  exact hh.2.2
end

end Hierarchy.Family

end STLC3
