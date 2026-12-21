/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OfferCompact
public import STLC3.Residual
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m}

/-- One finite list with its initial set (including cut weights) and
the common time bound. The bound is imposed on the sum of durations. -/
structure PriceData (X : System m) where
  B : X.Region
  δ : ℝ
  chart : System.Chart B δ
  S : Set (State × ℝ)
  L : Layout m
  T : ℝ
  compact : IsCompact S
  origin : 0 ∈ S
  weights : ∀ s ∈ S, 0 ≤ s.2
  prices : ∀ i ∈ L, 1 ≤ i.2
  pos : 0 < T
  small : T ≤ δ
  size : ∀ s ∈ S, ‖s.1‖ + B.M*T ≤ δ

namespace Frame

def objective (F : Frame) (b : ℝ≥0) (l : ℝ) (x : Plane) (o : Offer) : ℝ :=
  F.Z o.1.1 + b * ‖x - F.P o.1.1‖ + l * o.2.1

lemma objective_lip (F : Frame) (b : ℝ≥0) (l : ℝ) (x y : Plane) (o : Offer) :
    F.objective b l x o - F.objective b l y o ≤ b * ‖x-y‖ := by
  unfold objective
  have hd := dist_triangle x y (F.P o.1.1)
  simp only [dist_eq_norm] at hd
  have h := mul_le_mul_of_nonneg_left hd b.coe_nonneg
  linarith

end Frame

namespace PriceData
variable (D : PriceData X) (F : Frame) (b : ℝ≥0) (l : ℝ) (x : Plane)

def candidates := X.offers D.S D.L D.T

lemma contains_zero : 0 ∈ D.candidates := System.offers_origin D.origin D.pos.le

lemma compact_candidates : IsCompact D.candidates :=
  D.chart.compact D.compact D.pos.le D.small D.size D.L

lemma bounds {o : Offer} (ho : o ∈ D.candidates) :
    0 ≤ o.1.2 ∧ 0 ≤ o.2.2 ∧ o.2.2 ≤ o.2.1 ∧ o.2.2 ≤ D.T :=
  System.offers_bounds ho D.prices D.weights

def value : ℝ := sInf (F.objective b l x '' D.candidates)

def Minimizes (o : Offer) := o ∈ D.candidates ∧ F.objective b l x o = D.value F b l x

lemma least : IsLeast (F.objective b l x '' D.candidates) (D.value F b l x) := by
  obtain ⟨o,ho,hm⟩ := D.compact_candidates.exists_isMinOn ⟨0,D.contains_zero⟩
    (f := F.objective b l x) (by unfold Frame.objective; fun_prop)
  have hh : IsLeast (F.objective b l x '' D.candidates) (F.objective b l x o) := by
    refine ⟨⟨o,ho,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  unfold value
  rwa [hh.csInf_eq]

theorem attained : ∃ o, D.Minimizes F b l x o := (D.least F b l x).1

lemma value_le {o : Offer} (ho : o ∈ D.candidates) :
    D.value F b l x ≤ F.objective b l x o := (D.least F b l x).2 ⟨o,ho,rfl⟩

lemma upper : D.value F b l x ≤ b * ‖x‖ := by
  simpa [Frame.objective] using D.value_le F b l x D.contains_zero

theorem continuous : Continuous (Function.uncurry (D.value F b)) :=
  D.compact_candidates.continuous_sInf
    (f := fun p : ℝ × Plane => F.objective b p.1 p.2)
    (by
      change Continuous (fun p : (ℝ × Plane) × Offer => F.objective b p.1.1 p.1.2 p.2)
      unfold Frame.objective
      fun_prop)

theorem lipschitz : LipschitzWith b (D.value F b l) := by
  have aux (x y : Plane) : D.value F b l x - D.value F b l y ≤ b * ‖x-y‖ := by
    obtain ⟨o,ho,he⟩ := D.attained F b l y
    rw [← he]
    exact (sub_le_sub (D.value_le F b l x ho) le_rfl).trans
      (F.objective_lip b l x y o)
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨aux x y,by rw [norm_sub_rev]; exact aux y x⟩

theorem ae_deriv : ∀ᵐ x ∂volume, DifferentiableAt ℝ (D.value F b l) x :=
  (D.lipschitz F b l).ae_differentiableAt

theorem attained_plan : ∃ (s : State × ℝ), s ∈ D.S ∧ ∃ w : Plan m, w.layout = D.L ∧
    w.Positive ∧ w.time ≤ D.T ∧ F.objective b l x (w.record X s) = D.value F b l x := by
  obtain ⟨o,⟨s,hs,w,hl,hw,ht,rfl⟩,he⟩ := D.attained F b l x
  exact ⟨s,hs,w,hl,hw,ht,he⟩

end PriceData
end STLC3
