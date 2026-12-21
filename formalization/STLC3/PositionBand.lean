/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionHorizontal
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

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

variable {α β : ℝ → ℝ}

def Zone (P : ℝ × ℝ → Prop) (C : ℝ) (α β : ℝ → ℝ) (p : ℝ × ℝ) :=
  -C ≤ α p.1 ∧ β p.1 ≤ C ∧ p.2 ∈ Ioo (α p.1) (β p.1) ∧
    ∀ z ∈ Ioo (α p.1) (β p.1), P (p.1,z)

variable {P V Q : ℝ × ℝ → Prop}

lemma zone_rel (hp : Rel P) (ha : Func α) (hb : Func β) (C : ℝ) :
    Rel (Zone P C α β) := by
  have X := Func.fst (E := ℝ) (F := ℝ)
  have Y := Func.snd (E := ℝ) (F := ℝ)
  have A := ha.comp X
  have B := hb.comp X
  have z := Func.snd (E := ℝ × ℝ) (F := ℝ)
  exact ((Func.const (-C)).le A).and ((B.le (Func.const C)).and
    (((A.lt Y).and (Y.lt B)).and ((((A.comp Func.fst).lt z).and (z.lt (B.comp Func.fst))).imp
      (hp.comp ((X.comp Func.fst).prod z))).univ))

lemma split_height {W S : Set ℝ} (hv : v ∈ W)
    (hs : ∀ᶠ s in 𝓝[>] (0:ℝ), v+s ∈ S) :
    v ∈ frontier W ∨ v ∈ frontier (W ∩ S) ∨ v ∈ interior (W ∩ S) := by
  by_cases h : v ∈ interior W
  · have ht : Tendsto (fun r => v+r) (𝓝[>] (0:ℝ)) (𝓝 v) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_add v
    have hh : v ∈ closure (W ∩ S) :=
      mem_closure_of_tendsto ht ((ht.eventually (eventually_mem_set.mpr
        (mem_interior_iff_mem_nhds.mp h))).and hs)
    by_cases he : v ∈ interior (W ∩ S)
    · exact Or.inr (Or.inr he)
    exact Or.inr (Or.inl ⟨hh,he⟩)
  exact Or.inl ⟨subset_closure hv,h⟩

lemma enclose {W : Set ℝ} (hl : l < v) (hu : v < u) (hv : v ∈ interior W) :
    ∃ a b, (a = l ∨ a ∈ frontier W) ∧ (b = u ∨ b ∈ frontier W) ∧
      l ≤ a ∧ b ≤ u ∧ v ∈ Ioo a b ∧ Ioo a b ⊆ W := by
  obtain ⟨a,ha,ha',h₁⟩ := left_wall hl.le (interior_subset hv)
  obtain ⟨b,hb,hb',h₂⟩ := right_wall hu.le (interior_subset hv)
  have hn : v ∉ frontier W := fun h => h.2 hv
  have h₃ : a < v := ha.2.lt_of_ne (by
    rintro rfl; exact ha'.elim (fun e => hl.ne' e) hn)
  have h₄ : v < b := hb.1.lt_of_ne (by
    rintro rfl; exact hb'.elim (fun e => hu.ne e) hn)
  refine ⟨a,b,ha',hb',ha.1,hb.2,⟨h₃,h₄⟩,fun z hz => ?_⟩
  rcases le_total z v with h|h
  · exact h₁ ⟨hz.1,h⟩
  exact h₂ ⟨h,hz.2⟩

theorem height_menu (hv : Rel V) (hq : Rel Q)
    (he : ∀ t v, ∀ᶠ s in 𝓝[>] (0:ℝ), Q (t,v+s)) (C : ℝ) :
    ∃ S : Finset (ℝ → ℝ), (∀ α ∈ S, Func α) ∧
      ∀ t v, v ∈ Icc (-C) C → V (t,v) →
        (∃ α : ↥S, v = α.val t) ∨
        ∃ α β : ↥S, Zone (fun p => V p ∧ Q p) C α β (t,v) := by
  classical
  obtain ⟨I,hI,hI'⟩ := hv.fronts
  obtain ⟨J,hJ,hJ'⟩ := (hv.and hq).fronts
  let S := insert (fun _ : ℝ => -C) (insert (fun _ : ℝ => C) (I ∪ J))
  have hl : (fun _ => -C) ∈ S := Finset.mem_insert_self ..
  have hu : (fun _ => C) ∈ S := by unfold S; simp
  refine ⟨S,?_,fun t v hw hd => ?_⟩
  · intro α ha
    simp only [S,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|rfl|h|h
    · exact Func.const _
    · exact Func.const _
    · exact hI _ h
    exact hJ _ h
  have h (x) (hx : x = -C ∨ x = C ∨ x ∈ frontier {z | V (t,z)} ∨
      x ∈ frontier {z | V (t,z) ∧ Q (t,z)}) : ∃ α : ↥S, x = α.val t := by
    rcases hx with h|h|h|h
    · exact ⟨⟨_,hl⟩,h⟩
    · exact ⟨⟨_,hu⟩,h⟩
    · obtain ⟨α,hα,ht⟩ := hI' t x h
      exact ⟨⟨α,by simp [S,hα]⟩,ht⟩
    obtain ⟨α,hα,ht⟩ := hJ' t x h
    exact ⟨⟨α,by simp [S,hα]⟩,ht⟩
  rcases hw.1.eq_or_lt with h₁|h₁
  · exact Or.inl (h v (Or.inl h₁.symm))
  rcases hw.2.eq_or_lt with h₂|h₂
  · exact Or.inl (h v (Or.inr (Or.inl h₂)))
  rcases split_height (W := {z | V (t,z)}) (S := {z | Q (t,z)}) hd (he t v) with hs|hs|hs
  · exact Or.inl (h v (Or.inr (Or.inr (Or.inl hs))))
  · exact Or.inl (h v (Or.inr (Or.inr (Or.inr hs))))
  obtain ⟨a,b,ha,hb,h₃,h₄,h₅,h₆⟩ := enclose h₁ h₂ hs
  obtain ⟨α,rfl⟩ := h a (ha.imp_right fun hp => Or.inr (Or.inr hp))
  obtain ⟨β,rfl⟩ := h b (Or.inr (hb.imp_right fun hp => Or.inr hp))
  exact Or.inr ⟨α,β,h₃,h₄,h₅,fun _ h => h₆ h⟩

end Position
end STLC3
