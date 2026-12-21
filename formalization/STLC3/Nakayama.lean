/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GermNoetherian
public import STLC3.Division
public import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {R : Type*} [CommRing R]

lemma finite_initial [IsNoetherianRing R] (g : ℕ → R) :
    ∃ d : ℕ, 0 < d ∧ Ideal.span (range g) =
      Ideal.span (range fun i : Fin d => g i.val) := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range g)).mp
    (IsNoetherian.noetherian (R := R) _)
  choose k hk using fun x : s => hs x.property
  obtain ⟨n,hn⟩ := Finite.bddAbove_range k
  refine ⟨n+1,Nat.succ_pos _,le_antisymm ?_ ?_⟩
  · rw [show Ideal.span (range g) = Ideal.span (s:Set R) from he]
    apply Ideal.span_mono
    intro x hx
    let j : s := ⟨x,hx⟩
    exact ⟨⟨k j,Nat.lt_succ_of_le (hn (mem_range_self j))⟩,hk j⟩
  exact Ideal.span_mono (range_comp_subset_range (Fin.val (n := n+1)) g)

lemma finite_tail [IsNoetherianRing R] (g a : ℕ → R) {y : R} (hy : y ∈ Ring.jacobson R)
    (h : ∀ i, g i = a i + y * g (i+1)) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Fin d → R, g d = ∑ i, b i * a i.val := by
  let G := Ideal.span (range g)
  let C := Ideal.span (range a)
  have ht : G ≤ C := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian G)
      (le_refl (Ring.jacobson R))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨a i,Ideal.subset_span (mem_range_self _),y*g (i+1),
      Submodule.smul_mem_smul hy (Ideal.subset_span (mem_range_self _)),(h i).symm⟩
  obtain ⟨d,hd,he⟩ := finite_initial a
  have hm : g d ∈ Ideal.span (range fun i : Fin d => a i.val) := by
    rw [← he]
    exact ht (Ideal.subset_span (mem_range_self _))
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hm
  exact ⟨d,hd,b,hb.symm⟩

lemma expand_tail (g a : ℕ → R) {y : R} (h : ∀ i, g i = a i + y * g (i+1)) (d : ℕ) :
    g 0 = (∑ i : Fin d, y^i.val * a i.val) + y^d * g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    conv => lhs; rw [ih]
    rw [h d,pow_succ]
    ring

end AnalyticGerm
end STLC3
