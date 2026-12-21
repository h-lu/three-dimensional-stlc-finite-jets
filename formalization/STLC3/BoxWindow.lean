/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxData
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

include fit in
lemma contained (x : Fin N) (hu : Inside u) : h.Inside l r (G.raw.q x u) :=
  (fit x).inside (G.on x hu)

include A W fit

lemma box_sector (x : Fin N) (hu : Inside u) :
    (G.inBox V).x x u ≠ 0 ∧ (G.inBox V).y x u ≠ 0 ∧
    mag tiny ((G.inBox V).q x u) ≲ₐ (G.inBox V).x x u := by
  have hq := G.contained fit x hu
  rw [← abs_ne_zero,← abs_ne_zero (a := (G.inBox V).y x u),← Dominated.abs_right,
    G.box_x_abs,G.box_y_abs,abs_ne_zero,abs_ne_zero,Dominated.abs_right]
  exact ⟨(W.rad_pos hq).ne',(W.width_pos hq).ne',
    (Skew.field_bound (G.raw_limit x hu) V.box.coordinates.toChart V.box.χ_zero).trans
      (W.radius A hq)⟩

lemma box_paid (x : Fin N) (hu : Inside u) :
    (G.inBox V).x x u * G.raw.charge ≲ₐ G.area V x u := by
  have hq := G.contained fit x hu
  have ht : (G.inBox V).x x u ≲ₐ mag tiny (F.P ∘ G.raw.q x u) := by
    rw [← Dominated.abs_left,G.box_x_abs,Dominated.abs_left]
    exact (V.rad_le hq.limit).trans (W.plane A hq)
  exact (ht.mul_right _).trans (G.box_crossing V A x hu)

include hr

lemma axis (x : Fin N) (hu : Inside u) (hd : (G.inBox V).Y (G.l x) 0 ≠ 0) :
    Node.AxisDet f V ⟨G.letter (G.l x),G.label_fast V A _ hd⟩ (V.order (G.letter (G.l x)))
      (G.idx x) (G.time x u) := by
  have hm := (fit x).mem W.bound
  rw [G.tag] at hm
  exact W.axisdet A hm (V.order_spec hr _) (G.live x) (G.tag x) (G.on x hu)
    (G.contained fit x hu)

lemma box_lower (x : Fin N) (hu : Inside u) (hd : (G.inBox V).Y (G.l x) 0 ≠ 0) :
    |(G.inBox V).y x u| +
      |(G.inBox V).x x u * AxisChoice.size (V.order (G.letter (G.l x))) ((G.inBox V).x x u)| ≲ₐ
      G.area V x u := by
  have hh := (G.axis A W hr fit x hu hd).area
  have hq := G.contained fit x hu
  rw [G.sampled,V.spread_eq _ (W.rad_pos hq) (W.width_pos hq),← Dominated.abs_right,
    G.box_area_abs V x hu,Dominated.abs_right] at hh
  rw [G.box_x,G.box_y]
  exact hh

lemma box_height (x : Fin N) (hu : Inside u) (he : G.letter (G.l x) = V.ref) :
    ∃ δ : Value tiny, δ ≪ₐ G.raw.charge ∧
      (G.inBox V).z x u ≲ₐ |(G.inBox V).y x u| + |δ| := by
  have hd := (G.box_fast V (G.l x)).mpr (by rw [he]; exact V.ref_moving)
  obtain ⟨δ,hδ,hh⟩ := (G.axis A W hr fit x hu hd).height
  rw [G.sampled,he,V.ref_order hr,View.spread,View.radialOrder,AxisChoice.size_none,
    mul_zero,add_zero] at hh
  rw [G.box_z,G.box_y_abs]
  exact ⟨δ,hδ.trans ((baseCharge_le A.actual (G.idx x)).trans ((G.drawn (G.l x)).cost x)),hh⟩

end GroupWord
end Hierarchy.Family

end STLC3
