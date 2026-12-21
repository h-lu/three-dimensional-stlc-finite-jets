/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.View
open MonotoneChart Transport
variable {m : ℕ} {X : System m} {F : Frame} {H : Fan F X} (V : View H)

lemma order_field (hr : AxisChoice.Ready F X) (d : Label m) :
    FlowWord.Order F (V.box.field d) (V.order d) := by
  cases he : V.order d with
  | none =>
    filter_upwards [V.infinite_order hr he] with t ht
    rw [V.box.across,V.box.climb]
    exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩
  | some k =>
    obtain ⟨c,h,hc,ha,hz⟩ := V.finite_order hr he
    exact ⟨c,h,hc,ha.congr (Eventually.of_forall fun t => (V.box.across d t).symm),
      hz.congr (Eventually.of_forall fun t => (V.box.climb d t).symm)⟩

end FastSector.View

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}

lemma box_x (x : Fin N) (u : ℝ → ℝ) :
    (G.inBox V).x x u = along tiny (V.X₁ ∘ G.raw.q x u) :=
  along_eq.mpr (Eventually.of_forall fun _ => V.box.first_coord _)

lemma box_y (x : Fin N) (u : ℝ → ℝ) :
    (G.inBox V).y x u = along tiny (V.Y₁ ∘ G.raw.q x u) :=
  along_eq.mpr (Eventually.of_forall fun _ => V.box.second_coord _)

lemma box_z (x : Fin N) (u : ℝ → ℝ) :
    (G.inBox V).z x u = V.up (G.raw.q x u) :=
  along_eq.mpr (Eventually.of_forall fun _ => V.box.third_coord _)

lemma box_x_abs (x : Fin N) (u : ℝ → ℝ) :
    |(G.inBox V).x x u| = |V.rad (G.raw.q x u)| := by rw [G.box_x,V.rad_abs]

lemma box_y_abs (x : Fin N) (u : ℝ → ℝ) :
    |(G.inBox V).y x u| = |V.width (G.raw.q x u)| := by rw [G.box_y,V.width_abs]

lemma box_linked (he : x.val+1 = y.val) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ((G.inBox V).A x).q (s,1) = ((G.inBox V).A y).q (s,0) ∧
    ((G.inBox V).A x).p (s,1) = ((G.inBox V).A y).p (s,0) := by
  filter_upwards [f.common_endpoint _ (G.order (show x < y by omega)) (G.gap x y he)]
    with s ⟨hq,hp⟩
  simp only [inBox,Sheet.convertSheet,hq,hp,and_self]

variable (A : f.Scene b α μ R k)
lemma box_fast (d : κ) : (G.inBox V).Y d 0 ≠ 0 ↔ X.vertex (G.letter d) 0 ≠ 0 := by
  refine not_iff_not.mpr ⟨?_,fun h => V.box.field_zero h⟩
  intro h
  have he := (V.box.relates (G.letter d)).atPoint
  rw [V.box.χ_zero,show V.box.field (G.letter d) 0 = 0 from h] at he
  rw [← V.box.coordinates.cancel (X.vertex (G.letter d) 0),he,map_zero]

include A in
lemma label_fast (d : κ) (hd : (G.inBox V).Y d 0 ≠ 0) :
    F.P (X.vertex (G.letter d) 0) ≠ 0 := by
  intro he
  apply (G.box_fast V d).mp hd
  rw [← F.point_coord (X.vertex _ _),he,A.orientation.fields A.rest]
  exact map_zero _

end GroupWord
end Hierarchy.Family

end STLC3
