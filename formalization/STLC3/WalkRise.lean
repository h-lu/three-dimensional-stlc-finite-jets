/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GraphUniform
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

open STLC3.Crossing Tame
variable {p q p' q' : State → ℝ}

variable {f} {g : ℝ → ℝ}

lemma Ascends.rises (h : f.Ascends s (fun _ => 1) q)
    (ht : 0 ≤ f.dur s) (hl : ∀ j, f.Live j ↔ 0 < f.dur s j)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ f.duration s)
    (hc : ∀ t ∈ Icc x y, ContinuousAt (q ∘ f.walk s) t)
    (h₀ : 0 ≤ q (f.walk s x)) : 0 < q (f.walk s y) := by
  have hs : IsClosed ({t | 0 ≤ q (f.walk s t)} ∩ Icc x y) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const (fun t h => (hc t h).continuousWithinAt)
  have hp : Icc x y ⊆ {t | 0 ≤ q (f.walk s t)} := by
    apply hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
    intro t hu hi
    have hn : 0 ≤ q (f.walk s t) := hi (right_mem_Icc.mpr hu.1)
    rcases hn.eq_or_lt with he|he
    · obtain ⟨j,hj⟩ := tick_right (t := f.dur s) (x := t) ⟨hx.trans hu.1,hu.2.trans_le hy⟩
      have hd : 0 < f.dur s j := by linarith [hj.1,hj.2]
      obtain ⟨g,v,hv,hg,hg₀,hg'⟩ := h.local_derivative ht ((hl j).mpr hd)
        (Ico_subset_Icc_self hj) he.symm
      filter_upwards [Traverse.right_pos hg hv,Ioo_mem_nhdsGT hj.2] with r hr hr'
      rw [hg₀,hg' r ⟨hj.1.trans hr'.1.le,hr'.2.le⟩,one_mul] at hr
      exact hr.le
    exact ((hc t (Ico_subset_Icc_self hu)).eventually_const_le he).filter_mono nhdsWithin_le_nhds
  refine (show 0 ≤ q (f.walk s y) from hp (right_mem_Icc.mpr hxy.le)).lt_of_ne ?_
  intro he
  obtain ⟨t,ht,hl'⟩ := (((h.up ht hl) y ⟨hx.trans_lt hxy,hy⟩ he.symm).1.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hxy))).exists
  change (1:ℝ)*q (f.walk s t) < 0 at ht
  rw [one_mul] at ht
  exact ht.not_ge (hp (Ioo_subset_Icc_self hl'))

def Rises (f : Family B D F i X univ K) (s : ℝ) (p q : State → ℝ) (g : ℝ → ℝ)
    (σ : ℝ) :=
  ∀ x y, 0 ≤ x → x < y → y ≤ f.duration s →
    (∀ t ∈ Icc x y, 0 < p (f.walk s t)) →
    0 ≤ σ*(q (f.walk s x)-g (p (f.walk s x))) →
    0 < σ*(q (f.walk s y)-g (p (f.walk s y)))

namespace Scene
variable (A : f.Scene b α μ R k)
include A

/-- The threshold for the word parameter may depend on the chosen
graph. This gives monotonicity of comparisons at fixed constants. -/
theorem graph_rises (hp : Level F p) (hq : Level F q) (hn : wedge F p q ≠ 0)
    (hg : Func g) (hσ : ∀ j, f.Live j → f.turnSign j = σ) (hs : σ ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.Rises s p q g (σ*wedge F p q) := by
  filter_upwards [A.graph_ascends hp hq hn hg hσ hs,f.dur_nonneg,f.live_iff,
    f.walk_cont,f.walk_small hp.analytic.eventually_analyticAt,
    f.walk_small hq.analytic.eventually_analyticAt,f.walk_small (regular_near hp hg)]
    with s ha ht hl hc h₁ h₂ h₃ x y hx hxy hy hu hv
  have h (t : ℝ) (h : t ∈ Icc x y) : ContinuousAt
      (compareAt p q g (σ*wedge F p q) ∘ f.walk s) t :=
    (compare_cont (h₁ t) (h₂ t) (h₃ t (hu t h)) (hu t h)).comp hc.continuousAt
  simpa only [compareAt,ite_eq_left (hu y (right_mem_Icc.mpr hxy.le))] using
    ha.rises ht hl hx hxy hy h (by
      rwa [compareAt,ite_eq_left (hu x (left_mem_Icc.mpr hxy.le))])

end Scene
end Hierarchy.Family
end STLC3
