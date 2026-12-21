/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionEdge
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

/-- Move from x towards y without increasing the value of f. -/
def Down (f : ℝ → ℝ) (x y : ℝ) :=
  (y ≤ x ∧ ∀ z ∈ Ioo y x, 0 ≤ deriv f z) ∨
  (x ≤ y ∧ ∀ z ∈ Ioo x y, deriv f z ≤ 0)

lemma Down.le (hd : Down f x y) (hf : ∀ a ∈ uIcc x y, DifferentiableAt ℝ f a)
    (hz : z ∈ uIcc x y) : f z ≤ f x := by
  rcases hd with ⟨hy,hd⟩|⟨hy,hd⟩
  · rw [uIcc_of_ge hy] at hf hz
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc y x)
      (f := f) (fun _ h => (hf _ h).continuousAt.continuousWithinAt)
      (fun _ h => (hf _ (interior_subset h)).differentiableWithinAt)
      (by rwa [interior_Icc])
    exact hm hz (right_mem_Icc.mpr hy) hz.2
  rw [uIcc_of_le hy] at hf hz
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc x y)
    (f := f) (fun _ h => (hf _ h).continuousAt.continuousWithinAt)
    (fun _ h => (hf _ (interior_subset h)).differentiableWithinAt)
    (by rwa [interior_Icc])
  exact hm (left_mem_Icc.mpr hy) hz hz.1

def Boundary (f : ℝ → ℝ) (y : ℝ) :=
  y ∈ frontier {z | 0 ≤ deriv f z} ∨ y ∈ frontier {z | deriv f z ≤ 0}

lemma Boundary.zero (hy : Boundary f y) (hf : ContinuousAt (deriv f) y) :
    deriv f y = 0 := hy.elim (frontier_nonneg hf) (frontier_nonpos hf)

lemma descend (f : ℝ → ℝ) (hx : x ∈ Icc l u) :
    ∃ y ∈ Icc l u, Down f x y ∧ (y = l ∨ y = u ∨ Boundary f y) := by
  rcases le_total 0 (deriv f x) with h|h
  · obtain ⟨y,hy,he,hp⟩ := left_wall (P := {z | 0 ≤ deriv f z}) hx.1 h
    exact ⟨y,⟨hy.1,hy.2.trans hx.2⟩,Or.inl ⟨hy.2,fun _ h => hp ⟨h.1,h.2.le⟩⟩,
      he.imp_right fun hh => Or.inr (Or.inl hh)⟩
  obtain ⟨y,hy,he,hp⟩ := right_wall (P := {z | deriv f z ≤ 0}) hx.2 h
  exact ⟨y,⟨hx.1.trans hy.1,hy.2⟩,Or.inr ⟨hy.1,fun _ h => hp ⟨h.1.le,h.2⟩⟩,
    Or.inr (he.imp_right fun hh => Or.inr hh)⟩

abbrev Kernel := (ℝ × ℝ) × ℝ → ℝ

def row (k : Kernel) (t v a : ℝ) := k ((t,v),a)

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

structure RegularRow (f : ℝ → ℝ) (l u : ℝ) : Prop where
  diff : ∀ a ∈ Icc l u, DifferentiableAt ℝ f a
  cont : ∀ a ∈ Icc l u, ContinuousAt (deriv f) a

/-- v denotes normalized height, so the physical height is t v. -/
structure Range (k : Kernel) (t l u C M : ℝ) : Prop where
  width : l < u
  strip : M < C
  pos : 0 ≤ M
  regular : ∀ v ∈ Icc (-C) C, RegularRow (row k t v) l u
  bound : ∀ v ∈ Icc (-C) C, ∀ a ∈ Icc l u, |row k t v a| ≤ M
  lip : ∀ v ∈ Icc (-C) C, ∀ w ∈ Icc (-C) C, ∀ a ∈ Icc l u,
    |row k t v a - row k t w a| ≤ |v-w|/10

structure Strip (k : Kernel) (L U : ℝ → ℝ) (C M : ℝ) : Prop where
  tame : Func k
  lower : Func L
  upper : Func U
  left : FiniteGerm L
  right : FiniteGerm U
  valid : ∀ᶠ t in 𝓝[>] (0:ℝ), Range k t (L t) (U t) C M

end Position
end STLC3
