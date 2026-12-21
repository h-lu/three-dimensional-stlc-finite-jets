/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Brake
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

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius Singular

namespace Visit

structure WeakConflict (w : f.Visit) (V W : Field) : Prop where
  left : w.Negative V
  right : w.Negative W
  opposite : ∀ᶠ s in 𝓝[>] (0:ℝ), w.liftCross V s * w.liftCross W s ≤ 0

lemma Conflict.weak (h : w.Conflict V W) : w.WeakConflict V W :=
  ⟨h.left,h.right,h.opposite.mono fun _ hs => hs.le⟩

lemma Conflict.cancel (h : w.Conflict (X.vertex l) (X.vertex r)) (hc : X.Cancels l r v) :
    w.Negative (X.velocity v) := by
  obtain ⟨d,hd,hd'⟩ := h.left
  obtain ⟨e,he,he'⟩ := h.right
  obtain ⟨a,b,ha,hb,_,hv⟩ := hc.2.2
  refine ⟨a*d+b*e,by positivity,?_⟩
  filter_upwards [hd',he'] with s hs ht
  rw [hv,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hs ha.le,mul_le_mul_of_nonneg_left ht hb.le]

lemma Conflict.choose (h : w.Conflict V W) (hn : w.Negative (X.velocity v))
    (ha : AnalyticAt ℝ V 0) :
    w.WeakConflict V (X.velocity v) ∨ w.WeakConflict W (X.velocity v) := by
  have hh := (w.liftCross_analytic ha).fun_mul (w.liftCross_analytic (X.velocity_analytic v))
  rcases one.dichotomy (from_analytic hh).known (one.const 0) with hh|hh
  · exact .inl ⟨h.left,hn,hh⟩
  refine .inr ⟨h.right,hn,?_⟩
  filter_upwards [h.opposite,hh] with s hs ht
  have hp := mul_neg_of_neg_of_pos hs ht
  rw [mul_mul_mul_comm] at hp
  exact (neg_of_mul_neg_right hp (mul_self_nonneg _)).le

/-- The possible second input belongs to a finite set determined by X. -/
def SlowPair (w : f.Visit) :=
  (∃ l : Label m, F.P (X.vertex l 0) ≠ 0 ∧
    ∃ v ∈ X.still, w.WeakConflict (X.vertex l) (X.velocity v)) ∨
  ∃ u ∈ X.still, ∃ v ∈ X.still, w.Conflict (X.velocity u) (X.velocity v)

end Visit
namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma slow_pair (h : w.Conflict (X.vertex l) (X.vertex r))
    (he : ¬FastTest F X b w.raised) : w.SlowPair := by
  have hl := A.orientation.fields A.rest l
  have hr := A.orientation.fields A.rest r
  by_cases hp : F.P (X.vertex l 0) = 0
  · have hu := still_corner (i := l) (X := X) (flat_zero hl hp)
    by_cases hq : F.P (X.vertex r 0) = 0
    · exact .inr ⟨_,hu,_,still_corner (i := r) (X := X) (flat_zero hr hq),h⟩
    exact .inl ⟨r,hq,_,hu,h.swap.weak⟩
  by_cases hq : F.P (X.vertex r 0) = 0
  · exact .inl ⟨l,hp,_,still_corner (i := r) (X := X) (flat_zero hr hq),h.weak⟩
  obtain ⟨c,hc,hc'⟩ := (A.opposed h hp hq).antiparallel hl hr hp hq he
  have hv := brake_valid (cancels_of hc hc')
  rcases h.choose (h.cancel hv) (X.velocity_analytic (corner l)) with hh|hh
  · exact .inl ⟨l,hp,_,hv.still,hh⟩
  exact .inl ⟨r,hq,_,hv.still,hh⟩

theorem slow_failure (he : ∀ w : f.Visit, ¬FastTest F X b w.raised) (hn : ¬ f.Common) :
    ∃ w : f.Visit, w.SlowPair := by
  obtain ⟨w,l,r,h⟩ := A.conflict hn
  exact ⟨w,A.slow_pair h (he w)⟩

end Scene
end Hierarchy.Family
end STLC3
