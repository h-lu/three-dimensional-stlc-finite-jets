/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ComparableCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace GroupWord
variable (G : GroupWord f κ N) {V : View H} {x y : Fin N} {e : κ}
variable {h : f.Node a I} (A : f.Scene b α μ R k)
    (W : h.Window V l r) (hr : AxisChoice.Ready F X)
    (fit : ∀ x, h.InWindow l r (G.idx x))
open FlowWord
variable {g₀ : Fin B}

include A W hr fit in
lemma base_height (x : Fin N) (hu : Inside u) (he : G.letter (G.l x) = V.ref) :
    ∃ δ : Value tiny, δ ≪ₐ f.baseCharge ∧
      (G.inBox V).z x u ≲ₐ |(G.inBox V).y x u| + |δ| := by
  have hd := (G.box_fast V (G.l x)).mpr (by rw [he]; exact V.ref_moving)
  obtain ⟨δ,hδ,hh⟩ := (G.axis A W hr fit x hu hd).height
  rw [G.sampled,he,V.ref_order hr,View.spread,View.radialOrder,AxisChoice.size_none,
    mul_zero,add_zero] at hh
  rw [G.box_z,G.box_y_abs]
  exact ⟨δ,hδ,hh⟩

include A W hr fit in
theorem comparison (hf : (G.inBox V).Fast e (V.order ∘ G.letter))
    (he : G.letter e = V.ref) {U S : Value tiny} (hp : 0 < U) (hs : 0 < S)
    (hx : ∀ Q, h.Inside l r Q → V.rad Q ≲ₐ U ∧ U ≲ₐ V.rad Q)
    (hy : ∀ Q, h.Inside l r Q → V.width Q ≲ₐ S ∧ S ≲ₐ V.width Q) :
    (G.inBox V).Comparable e (V.order ∘ G.letter) U S f.baseCharge := by
  have hm (x : Fin N) (u : ℝ → ℝ) (hu : Inside u) :
      (G.inBox V).y x u ≲ₐ S ∧ S ≲ₐ (G.inBox V).y x u := by
    rw [← Dominated.abs_left,← Dominated.abs_right (y := (G.inBox V).y x u),
      G.box_y_abs,Dominated.abs_left,Dominated.abs_right]
    exact hy _ (G.contained fit x hu)
  obtain ⟨x,hx'⟩ := hf.occurs e
  refine ⟨hf,hp,hs,?_,hm,(baseCharge_le A.actual (G.idx x)).trans ((G.drawn e).cost x),?_⟩
  · intro y u hu
    rw [← Dominated.abs_left,← Dominated.abs_right (y := (G.inBox V).x y u),
      G.box_x_abs,Dominated.abs_left,Dominated.abs_right]
    exact hx _ (G.contained fit y hu)
  obtain ⟨δ,hδ,hh⟩ := G.base_height A W hr fit x left_in ((congrArg G.letter hx').trans he)
  exact ⟨x,δ,hδ,hh.take ((Dominated.abs_left.mpr (hm x _ left_in).1).trans
    (first hs.le (abs_nonneg _))) (last hs.le (abs_nonneg _))⟩

end GroupWord
end Hierarchy.Family

end STLC3
