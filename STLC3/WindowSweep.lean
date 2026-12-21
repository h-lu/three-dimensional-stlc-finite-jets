/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisBounds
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


def areaAt (f : Family B D F i X univ K) (V : View H) (j : Fin n) (u : ℝ → ℝ) :=
  along tiny (fun s => s * f.sweep j (fderiv ℝ V.π) (s,u s))

namespace Window
variable {h} (W : h.Window V l r)

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common)

variable {o : Option ℕ}

include A in
lemma det_lower (V : View H) (hj : f.Live j) (hu : f.OnSlot j u) :
    f.detAt j u ≲ₐ areaAt f V j u := by
  let c := Turn.area F (fderiv ℝ V.π 0)
  have hc : 0 < |c| := abs_pos.mpr V.π_area
  refine Transport.Slot.limited (C := 2/|c|) ?_
  filter_upwards [hu,(A.project_slot hj V.π_an V.π_flat V.π_area).filter_mono tiny_le] with s hs hh
  change |s * f.sweep j (fun _ => F.P) (s,u s)| ≤ 2/|c| * |s * f.sweep j (fderiv ℝ V.π) (s,u s)|
  rw [abs_mul,abs_mul,div_mul_eq_mul_div,le_div_iff₀ hc]
  have hh' : |c| * |f.sweep j (fun _ => F.P) (s,u s)| ≤
      2*|f.sweep j (fderiv ℝ V.π) (s,u s)| := (hh _ hs).2
  linarith only [mul_le_mul_of_nonneg_left hh' (abs_nonneg s)]

include W
lemma radialOrder_nn (hq : h.Inside l r Q) (o : Option ℕ) : 0 ≤ V.radialOrder o Q :=
  AxisChoice.size_nonneg o (W.rad_pos hq).le

lemma width_spread (hq : h.Inside l r Q) (o : Option ℕ) :
    V.width Q ≲ₐ V.spread o Q :=
  first (W.width_pos hq).le (mul_nonneg (W.rad_pos hq).le (W.radialOrder_nn hq o))

lemma radial_spread (hq : h.Inside l r Q) (o : Option ℕ) :
    V.rad Q * V.radialOrder o Q ≲ₐ V.spread o Q :=
  last (W.width_pos hq).le (mul_nonneg (W.rad_pos hq).le (W.radialOrder_nn hq o))

lemma spread_pos (hq : h.Inside l r Q) (o : Option ℕ) : 0 < V.spread o Q :=
  add_pos_of_pos_of_nonneg (W.width_pos hq)
    (mul_nonneg (W.rad_pos hq).le (W.radialOrder_nn hq o))

include A
lemma charged (hj : f.Live j) (hu : f.OnSlot j u) (hq : h.Inside l r (f.sampleAt j u)) :
    mag tiny (f.sampleAt j u) * f.slotCharge j ≲ₐ f.detAt j u :=
  ((W.plane A hq).mul_right _).trans (A.payment hj hu)

lemma paid (hj : f.Live j) (hu : f.OnSlot j u) (hq : h.Inside l r (f.sampleAt j u)) :
    V.rad (f.sampleAt j u) * f.slotCharge j ≲ₐ f.detAt j u :=
  ((V.rad_le hq.limit).mul_right _).trans (W.charged A hj hu hq)

end Window
end Node
end Hierarchy.Family
end STLC3
