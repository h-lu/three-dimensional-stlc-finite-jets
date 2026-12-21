/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {P : Set ℝ}

lemma left_wall (hl : l ≤ x) (hx : x ∈ P) :
    ∃ a ∈ Icc l x, (a = l ∨ a ∈ frontier P) ∧ Ioc a x ⊆ P := by
  by_cases h : Icc l x ⊆ P
  · exact ⟨l,⟨le_rfl,hl⟩,Or.inl rfl,Ioc_subset_Icc_self.trans h⟩
  let S := Icc l x ∩ Pᶜ
  have hn : S.Nonempty := by
    obtain ⟨a,ha,ha'⟩ := not_subset.mp h
    exact ⟨a,ha,ha'⟩
  have hb : BddAbove S := ⟨x,fun _ hz => hz.1.2⟩
  have hs := csSup_mem_closure hn hb
  have hw : sSup S ∈ Icc l x := isClosed_Icc.closure_subset
    (closure_mono (inter_subset_left (s := Icc l x) (t := Pᶜ)) hs)
  have he : Ioc (sSup S) x ⊆ P := by
    intro r hr
    by_contra hh
    exact hr.1.not_ge (le_csSup hb ⟨⟨hw.1.trans hr.1.le,hr.2⟩,hh⟩)
  refine ⟨_,hw,Or.inr ?_,he⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_,closure_mono inter_subset_right hs⟩
  rcases hw.2.eq_or_lt with ht|ht
  · exact ht.symm ▸ subset_closure hx
  apply closure_mono he
  rw [closure_Ioc ht.ne]
  exact ⟨le_rfl,ht.le⟩

lemma right_wall (hu : x ≤ u) (hx : x ∈ P) :
    ∃ b ∈ Icc x u, (b = u ∨ b ∈ frontier P) ∧ Ico x b ⊆ P := by
  by_cases h : Icc x u ⊆ P
  · exact ⟨u,⟨hu,le_rfl⟩,Or.inl rfl,Ico_subset_Icc_self.trans h⟩
  let S := Icc x u ∩ Pᶜ
  have hn : S.Nonempty := by
    obtain ⟨a,ha,ha'⟩ := not_subset.mp h
    exact ⟨a,ha,ha'⟩
  have hb : BddBelow S := ⟨x,fun _ hz => hz.1.1⟩
  have hs := csInf_mem_closure hn hb
  have hw : sInf S ∈ Icc x u := isClosed_Icc.closure_subset
    (closure_mono (inter_subset_left (s := Icc x u) (t := Pᶜ)) hs)
  have he : Ico x (sInf S) ⊆ P := by
    intro r hr
    by_contra hh
    exact hr.2.not_ge (csInf_le hb ⟨⟨hr.1,hr.2.le.trans hw.2⟩,hh⟩)
  refine ⟨_,hw,Or.inr ?_,he⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_,closure_mono inter_subset_right hs⟩
  rcases hw.1.eq_or_lt with ht|ht
  · exact ht ▸ subset_closure hx
  apply closure_mono he
  rw [closure_Ico ht.ne]
  exact ⟨ht.le,le_rfl⟩

lemma frontier_nonneg (hf : ContinuousAt f x) (hx : x ∈ frontier {y | 0 ≤ f y}) :
    f x = 0 := by
  rcases lt_trichotomy (f x) 0 with h|h|h
  · obtain ⟨y,hy,hp⟩ := (mem_closure_iff_frequently.mp hx.1).and_eventually
      (hf.eventually_lt_const h) |>.exists
    exact (hp.not_ge hy).elim
  · exact h
  exact (hx.2 (mem_interior_iff_mem_nhds.mpr
    ((hf.eventually_const_lt h).mono fun _ hs => hs.le))).elim

lemma frontier_nonpos (hf : ContinuousAt f x) (hx : x ∈ frontier {y | f y ≤ 0}) :
    f x = 0 := by
  have h := frontier_nonneg hf.neg (by simpa using hx)
  simpa using h

end Position
end STLC3
