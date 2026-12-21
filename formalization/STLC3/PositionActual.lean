/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionChoice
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

open System.Cut
variable {c d r s p q : ℝ}

/-- Height of an actual source graph, independently of the auxiliary
clipped critical value problem used to choose its horizontal position. -/
structure Actual (k : Kernel) (C M : ℝ) (B g : ℝ → ℝ) : Prop where
  finite : FiniteGerm g
  curve : Puiseux (height g)
  solves : ∀ᶠ t in 𝓝[>] (0:ℝ), |g t| ≤ M ∧
    HasDerivAt (height g) (row k t (g t) (B t)) t ∧ AbsolutelyContinuousOnInterval (height g) 0 t
  chase : ∀ H, FiniteGerm H →
    (∀ᶠ t in 𝓝[>] (0:ℝ), H t ∈ Icc (-C) C ∧ row k t (H t) (B t) < speed H t) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t < H t ∧ H t-g t ≤ 2*(speed H t-row k t (H t) (B t))

lemma Strip.actual (S : Strip k L U C M) (hB : Eligible L U B) :
    ∃ g, Actual k C M B g := by
  obtain ⟨b,hb,hb'⟩ := one_model hB.1.known
  have D := S.constant hb ((hb'.and hB.2).mono fun t h => by rw [← h.1]; exact h.2)
  let V := field k (fun _ => -C) (fun _ => C) (fun p => b p.1)
  have hl : Law V := D.law S
  obtain ⟨g,hg,hg',he⟩ := hl.solve (D.bound S)
  have heq : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ Icc (-C) C, V (t,v) = row k t v (B t) := by
    filter_upwards [hb'] with t ht z hz
    simp only [V,field,value,cutHeight,clip_id hz,ht]
  refine ⟨g,hg,hg',?_,fun H hH hh => ?_⟩
  · filter_upwards [he,heq,S.valid] with t ht h₀ R
    have hh := h₀ _ (abs_le.mp (ht.2.1.trans R.strip.le))
    exact ⟨ht.2.1,hh ▸ ht.2.2.1,ht.2.2.2⟩
  have hu := hl.chase hH hg
    ((hh.and heq).mono fun t h => (h.2 _ h.1.1).trans_lt h.1.2)
    (he.mono fun _ h => h.1)
  filter_upwards [hu,hh,heq] with t hu hh heq
  rwa [← heq _ hh.1]

lemma Actual.below (hg : Actual k C M B g) (T : Test k L U C A H) (hw : Wins k A H B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), height g t < height H t ∧
      ∀ a ∈ uIcc (A t) (B t), row k t (H t) a < speed H t := by
  obtain ⟨h,z,_,_,he⟩ := hw
  have hc := hg.chase H T.high ((T.side.and he).mono fun t h =>
    ⟨h.1.2.1,h.2.1.below _ right_mem_uIcc⟩)
  filter_upwards [hc,he,self_mem_nhdsWithin] with t hc he ht
  exact ⟨mul_lt_mul_of_pos_left hc.1 ht,he.1.below⟩

theorem Strip.actual_positions (S : Strip k L U C M) :
    ∃ (s : Finset (ℝ → ℝ)) (Z : ↥s → ℝ → ℝ),
      (∀ i : ↥s, Eligible L U i.val ∧ Actual k C M i.val (Z i)) ∧
      ∀ A H, Test k L U C A H → ∃ i : ↥s, Wins k A H i.val ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), height (Z i) t < height H t ∧
          ∀ a ∈ uIcc (A t) (i.val t), row k t (H t) a < speed H t := by
  obtain ⟨s,hs,he⟩ := S.positions
  choose Z hZ using fun i : ↥s => S.actual (hs _ i.property)
  refine ⟨s,Z,fun i => ⟨hs _ i.property,hZ i⟩,fun A H T => ?_⟩
  obtain ⟨B,hB,h⟩ := he A H T
  exact ⟨⟨B,hB⟩,h,(hZ ⟨B,hB⟩).below T h⟩

end Position
end STLC3
