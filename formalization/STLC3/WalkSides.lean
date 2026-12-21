/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Interlace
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

open STLC3.Crossing
variable {p q p' q' : State → ℝ}

/-- A test on every active slot, including both ends. -/
def Ascends (s : ℝ) (p q : State → ℝ) :=
  ∀ j, f.Live j → ∀ r ∈ Icc 0 (f.dur s j), q (f.strip j (s,r)) = 0 →
    ∃ v : ℝ, 0 < v ∧ HasDerivAt
      (fun t => p (f.strip j (s,t))*q (f.strip j (s,t))) v r

variable {f}
namespace Ascends
variable (h : f.Ascends s p q)
include h

lemma local_derivative (ht : 0 ≤ f.dur s) (hj : f.Live j)
    (hx : x ∈ Icc (tick (f.dur s) j.val) (tick (f.dur s) j.val+f.dur s j))
    (he : q (f.walk s x) = 0) :
    ∃ (g : ℝ → ℝ) (v : ℝ), 0 < v ∧ HasDerivAt g v x ∧ g x = 0 ∧
      ∀ t ∈ Icc (tick (f.dur s) j.val) (tick (f.dur s) j.val+f.dur s j),
        g t = p (f.walk s t)*q (f.walk s t) := by
  rw [f.walk_on ht hx] at he
  let a := tick (f.dur s) j.val
  have hr : x-a ∈ Icc 0 (f.dur s j) := ⟨sub_nonneg.mpr hx.1,by unfold a; linarith [hx.2]⟩
  obtain ⟨v,hv,hd⟩ := h j hj _ hr he
  have hh := hd.scomp x (h := fun t => t-a) ((hasDerivAt_id' x).sub_const a)
  rw [one_smul] at hh
  refine ⟨_,v,hv,hh,?_,?_⟩
  · exact mul_eq_zero_of_right _ he
  intro t hu
  rw [f.walk_on ht hu]
  rfl

theorem up (ht : 0 ≤ f.dur s) (hl : ∀ j, f.Live j ↔ 0 < f.dur s j) :
    Up (f.duration s) (p ∘ f.walk s) (q ∘ f.walk s) := by
  intro x hx he
  constructor
  · obtain ⟨j,hj⟩ := tick_left (t := f.dur s) hx
    have hp : 0 < f.dur s j := by linarith [hj.1,hj.2]
    obtain ⟨g,v,hv,hd,h₀,he'⟩ := h.local_derivative ht ((hl j).mpr hp) (Ioc_subset_Icc_self hj) he
    filter_upwards [Traverse.left_pos hd hv,Ioo_mem_nhdsLT hj.1] with t hu hh
    rw [he' t ⟨hh.1.le,hh.2.le.trans hj.2⟩,h₀] at hu
    exact hu
  intro hxt
  obtain ⟨j,hj⟩ := tick_right (t := f.dur s) ⟨hx.1.le,hxt⟩
  have hp : 0 < f.dur s j := by linarith [hj.1,hj.2]
  obtain ⟨g,v,hv,hd,h₀,he'⟩ := h.local_derivative ht ((hl j).mpr hp) (Ico_subset_Icc_self hj) he
  filter_upwards [Traverse.right_pos hd hv,Ioo_mem_nhdsGT hj.2] with t hu hh
  rw [he' t ⟨hj.1.trans hh.1.le,hh.2.le⟩,h₀] at hu
  exact hu

end Ascends

lemma walk_composed (f : Family B D F i X univ K) (hp : AnalyticAt ℝ p 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Continuous (p ∘ f.walk s) := by
  filter_upwards [f.walk_small hp.eventually_analyticAt,f.walk_cont] with s hs h
  exact continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt.comp h.continuousAt

theorem separated (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), f.Ascends s p q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Separated (f.duration s) (p ∘ f.walk s) (q ∘ f.walk s) := by
  filter_upwards [h,f.dur_nonneg,f.live_iff,f.walk_composed hp,f.walk_composed hq]
    with s ha ht hl h₁ h₂
  exact (ha.up ht hl).separated (h₁.mul h₂)

end Hierarchy.Family
end STLC3
