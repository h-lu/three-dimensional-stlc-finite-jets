/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceScale

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy

variable {D : ℕ} {d : Fin D} {x y : Fin D → ℕ} {h : Times D} {s : ℝ}

def reciprocal (x : Fin D → ℕ) : Times D := fun k => 1 / ((x k:ℝ)+1)

lemma valid_reciprocal (x : Fin D → ℕ) : Valid (reciprocal x) := by
  intro k
  unfold reciprocal
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simp) |>.trans (by simp)⟩

/-- At the selected depth the scale equals the small parameter. All
deeper scales are fixed, all ancestor scales tend to zero. -/
def Layers (d : Fin D) (y : Fin D → ℕ) (h : Times D) (s : ℝ) :=
  Valid h ∧ h d = s ∧ (∀ k < d, h k = reciprocal y k) ∧ ∀ k, d ≤ k → h k ≤ s

lemma Tail.layers (h : Tail d y x) : Layers d y (reciprocal x) (reciprocal x d) := by
  refine ⟨valid_reciprocal _,rfl,fun k hk => by simp [reciprocal,h.1 k hk],?_⟩
  intro k hk
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr (h.2 _ hk)) _

def base (d : Fin D) (y : Fin D → ℕ) : Times D :=
  fun k => if k < d then reciprocal y k else 0

lemma Layers.estimate (hl : Layers d y h s) : ‖h - base d y‖ ≤ s := by
  apply (pi_norm_le_iff_of_nonneg (hl.2.1 ▸ (hl.1 d).1.le)).mpr
  intro k
  rw [Pi.sub_apply,base]
  split
  · next hk => rw [hl.2.1.symm,hl.2.2.1 _ hk,sub_self,norm_zero]; exact (hl.1 d).1.le
  · next hk =>
    rw [sub_zero,Real.norm_eq_abs,abs_of_pos (hl.1 k).1]
    exact hl.2.2.2 _ (le_of_not_gt hk)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Times D} {v : E → ℝ}

lemma layers_test (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    FiniteTest (fun z => Layers d y (u z) (v z)) := by
  have ht : FiniteTest (fun z => Valid (u z)) :=
    FiniteTest.all (fun k => (FiniteTest.lt analyticAt_const (component hu k)).and
      (FiniteTest.le (component hu k) analyticAt_const))
  refine ht.and ((FiniteTest.eq (component hu d) hv).and
    ((FiniteTest.all fun k => ?_).and (FiniteTest.all fun k => ?_)))
  · by_cases hk : k < d
    · exact (FiniteTest.eq (component hu k) (analyticAt_const (v := reciprocal y k))).congr
        (Eventually.of_forall fun _ => by simp [hk])
    exact (FiniteTest.const True).congr (Eventually.of_forall fun _ => by simp [hk])
  · by_cases hk : d ≤ k
    · exact (FiniteTest.le (component hu k) hv).congr
        (Eventually.of_forall fun _ => by simp [hk])
    exact (FiniteTest.const True).congr (Eventually.of_forall fun _ => by simp [hk])

theorem Tail.frequently {P : Times D → ℝ → Prop} (d : Fin D) (y : Fin D → ℕ)
    (h : ∀ N, ∃ x, Tail d y x ∧ N ≤ x d ∧ P (reciprocal x) (reciprocal x d)) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ u, Layers d y u s ∧ P u s := by
  intro hn
  have ht : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show 0 < 1/((k:ℝ)+1) by positivity⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually hn)
  obtain ⟨x,hx,hx',he⟩ := h N
  exact hN (x d) hx' ⟨_,hx.layers,he⟩

end Hierarchy
end STLC3
