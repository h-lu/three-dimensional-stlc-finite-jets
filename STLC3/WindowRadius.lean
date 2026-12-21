/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ViewSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

namespace Window
variable {h} (W : h.Window V l r)

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common)

include W


lemma rad_pos (hq : h.Inside l r Q) : 0 < V.rad Q :=
  along_pos.mpr ((W.positive hq).mono fun _ h => h.1)

lemma width_pos (hq : h.Inside l r Q) : 0 < V.width Q :=
  along_pos.mpr ((W.positive hq).mono fun _ h => h.2)

lemma near (hq : h.Inside l r Q) (d : MonotoneChart.FastLabel F X)
    (hd : d ∈ fastSet F X I) :
    V.width Q ≲ₐ along tiny (H.y V.side d ∘ Q) := by
  refine Transport.Slot.limited (C := 2) ?_
  filter_upwards [W.fits,hq] with s hs ht
  rw [Function.comp_apply,V.y_abs]
  exact (hs.nearest.2 d hd _ ht).le

include A

lemma plane (hq : h.Inside l r Q) : mag tiny Q ≲ₐ mag tiny (F.P ∘ Q) := by
  obtain ⟨u,hu,he⟩ := hq.lift
  refine Transport.Slot.limited (C := F.invNorm*(1+2*b)) ?_
  filter_upwards [A.confined.filter_mono tiny_le,W.time hu,he] with s hs ht he
  have hh := F.norm_point (F.P (Q s)) (F.Z (Q s))
  rw [F.point_coord] at hh
  have hm := hs _ ht
  unfold pointTime at he
  rw [he] at hm
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  exact hh.trans (by rw [mul_assoc,Function.comp_apply]
                     apply mul_le_mul_of_nonneg_left _ F.invNorm_nonneg
                     linarith)

lemma radius (hq : h.Inside l r Q) : mag tiny Q ≲ₐ V.rad Q := by
  rw [← Dominated.abs_right,V.rad_abs,Dominated.abs_right]
  apply H.time_lower hq.limit
  apply (W.plane A hq).trans
  exact H.cover ((W.fits.and hq).mono fun _ h => h.1.region _ h.2)

lemma width_bound (hq : h.Inside l r Q) : V.width Q ≲ₐ V.rad Q :=
  (V.width_le hq.limit).trans (W.radius A hq)

lemma up_bound (hq : h.Inside l r Q) : V.up Q ≲ₐ V.rad Q :=
  (V.up_le hq.limit).trans (W.radius A hq)

end Window
end Node
end Hierarchy.Family
end STLC3
