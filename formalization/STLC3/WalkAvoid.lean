/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {r x y t d a σ : ℝ} {j} {l : Fin n}

def used (s x : ℝ) := plan i (f.coeffs s) (allocation (f.dur s) x)
def leftOver (s x : ℝ) := plan i (f.coeffs s) (f.dur s-allocation (f.dur s) x)

lemma used_finish (s x : ℝ) : (f.used s x).finish X (f.start s) = f.walk s x := Times.finish

lemma walk_slice : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ Ioc 0 (f.duration s),
    (f.priced s).Slice X (f.start s) (f.used s x) (f.leftOver s x) ∧
    (f.used s x).time = x := by
  have hh := f.times_small (p := fun z => ∀ j : Fin n, Divided j z.1 z.2.1 →
      endpoint i X (endpoint i X z.2.2 z.1) z.2.1 = endpoint i X z.2.2 (z.1+z.2.1))
    (eventually_all.mpr fun j => divided_flow i X j)
  filter_upwards [hh,f.dur_nonneg] with s he ht x hx
  have hb := allocation_bound ht x
  obtain ⟨j,hj⟩ := tick_left (t := f.dur s) hx
  have hn : Divided j (allocation (f.dur s) x) (f.dur s-allocation (f.dur s) x) := by
    rw [allocation_range ht (Ioc_subset_Icc_self hj)]
    exact (Visit.spent_valid ht ⟨sub_nonneg.mpr hj.1.le,by linarith [hj.2]⟩).2.2
  have hl := slice_of_endpoint hb.1 (sub_nonneg.mpr hb.2) (he _ hb j hn) (f.coeffs s)
  rw [add_sub_cancel] at hl
  exact ⟨hl,by rw [used,Times.time,allocation_sum ht (Ioc_subset_Icc_self hx)]⟩

variable {f}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem avoids : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ Ioc 0 (f.duration s),
    F.P (f.walk s x) ≠ 0 ∧
    ∀ r ∈ Icc 0 A.stage.cut.η, F.P (f.walk s x) ≠ A.stage.cut.arc r := by
  filter_upwards [A.actual.no_return A.pos A.width A.groups,f.walk_slice] with s h he x hx
  obtain ⟨hu,hte⟩ := he x hx
  rw [← f.used_finish]
  exact ⟨(h hu).1,(h hu).2 (hte.symm ▸ hx.1)⟩

theorem confined : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ Ioc 0 (f.duration s),
    |F.Z (f.walk s x)| ≤ 2*b*‖F.P (f.walk s x)‖ := by
  filter_upwards [A.actual.source_bounds A.width,f.walk_slice,A.actual.observe,f.dur_nonneg]
    with s h he ho ht x hx
  obtain ⟨o⟩ := ho
  obtain ⟨hu,_⟩ := he x hx
  have hc : 0 ≤ (f.used s x).cost := by
    rw [used,Times.cost]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (zero_le_one.trans (o.lower j))
      ((allocation_bound ht x).1 j)
  have h₁ := (h hu).1 _ A.stage.left.origin
  have h₂ := (h hu).2 _ A.stage.right.origin
  have hz := mul_nonneg o.pos.le hc
  have hd := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (F.restartRate_nonneg b A.stage.left.B) hu.after.time_nonneg)
  have hv := nonneg_of_mul_nonneg_right (hz.trans h₁) hd
  simp only [Frame.gain,Prod.fst_zero,map_zero,sub_zero,zero_sub,norm_neg,f.used_finish]
    at hv h₂
  have hl := mul_le_mul_of_nonneg_right (A.penalty.trans (show (b:ℝ) ≤ 2*b by
    linarith [b.coe_nonneg])) (norm_nonneg (F.P (f.walk s x)))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Scene
end Hierarchy.Family
end STLC3
