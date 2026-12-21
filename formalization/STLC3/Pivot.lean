/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OpenSelection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Quadratic
open Module

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

def OnKernel (A : V →L[ℝ] W) (Q : Form V) :=
  ∀ x, A x = 0 → 0 ≤ Q x x

def remove (w : V) (L : V →L[ℝ] ℝ) : V →L[ℝ] V :=
  L w • ContinuousLinearMap.id ℝ V - (ContinuousLinearMap.toSpanSingleton ℝ w).comp L

lemma remove_apply (w : V) (L : V →L[ℝ] ℝ) (x : V) :
    remove w L x = L w • x - L x • w := rfl

lemma remove_self (w : V) (L : V →L[ℝ] ℝ) : remove w L w = 0 := sub_self _

/-- A fixed lower-dimensional domain for all the elimination maps
using the same pivot, even when the functional varies. -/
lemma hyperplane [FiniteDimensional ℝ V] {w : V} (hw : w ≠ 0) :
    ∃ S : Submodule ℝ V, finrank ℝ S < finrank ℝ V ∧
      ∀ x, ∃ u : S, ∀ L : V →L[ℝ] ℝ, remove w L u = remove w L x := by
  obtain ⟨L,_,hl⟩ := exists_dual_vector'' ℝ w
  let A : V →L[ℝ] ℝ := ‖w‖⁻¹ • L
  have ha : A w = 1 := by
    change ‖w‖⁻¹ * L w = 1
    rw [hl]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  let S := LinearMap.ker A.toLinearMap
  have hn : S ≠ ⊤ := by
    intro hs
    have h : A w = 0 := show w ∈ S by rw [hs]; trivial
    exact one_ne_zero (ha.symm.trans h)
  refine ⟨S,Submodule.finrank_lt hn,fun x => ?_⟩
  have he : x - A x • w ∈ S := by
    change A (x-A x • w) = 0
    rw [map_sub,map_smul,ha,smul_eq_mul,mul_one,sub_self]
  refine ⟨⟨_,he⟩,fun B => ?_⟩
  change remove w B (x - A x • w) = _
  rw [map_sub,map_smul,remove_self,smul_zero,sub_zero]

variable {w : V} {S : Submodule ℝ V}
    (hs : ∀ x, ∃ u : S, ∀ L : V →L[ℝ] ℝ, remove w L u = remove w L x)

include hs

lemma constraint {A : V →L[ℝ] W} {D : W →L[ℝ] ℝ} (ha : D (A w) ≠ 0) (Q : Form V) :
    let M := (remove w (D.comp A)).comp S.subtypeL
    OnKernel A Q ↔ OnKernel (A.comp M) (Q.bilinearComp M M) := by
  intro M
  refine ⟨fun h u => h (M u),fun h x hx => ?_⟩
  obtain ⟨u,hu⟩ := hs x
  have hm : M u = D (A w) • x := by
    change remove w (D.comp A) u = _
    simp only [hu,remove_apply,ContinuousLinearMap.comp_apply,hx,map_zero,zero_smul,sub_zero]
  have ha' : A (M u) = 0 := by rw [hm,map_smul,hx,smul_zero]
  have hh : 0 ≤ Q (M u) (M u) := h u ha'
  simp only [hm,map_smul,smul_apply,smul_eq_mul] at hh
  rw [← mul_assoc,← sq] at hh
  exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero ha)

def pair (Q : Form V) (w : V) := Q w + Q.flip w

lemma square {Q : Form V} (hp : 0 < Q w w) :
    let M := (remove w (pair Q w)).comp S.subtypeL
    (∀ x, 0 ≤ Q x x) ↔ ∀ u : S, 0 ≤ Q (M u) (M u) := by
  intro M
  refine ⟨fun h u => h (M u),fun h x => ?_⟩
  obtain ⟨u,hu⟩ := hs x
  have hm : M u = (Q w w + Q w w) • x - (Q w x + Q x w) • w := by
    change remove w (pair Q w) u = _
    rw [hu]
    rfl
  have he : (2 * Q w w)^2 * Q x x =
      Q (M u) (M u) + Q w w * (Q w x + Q x w)^2 := by
    rw [hm]
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (2 * Q w w)^2)
  rw [he]
  exact add_nonneg (h u) (mul_nonneg hp.le (sq_nonneg _))

end Quadratic
end STLC3
