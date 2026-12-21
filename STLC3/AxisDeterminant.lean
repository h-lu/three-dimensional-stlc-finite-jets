/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowSweep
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

open MonotoneChart

/-- Estimates on the actual active fast segment, in the sector coordinates.
Here the Euler derivative in the area column uses the original parameter. -/
structure AxisDet (f : Family B D F i X univ K) (V : View H)
    (d : FastLabel F X) (o : Option ℕ) (j : Fin n) (u : ℝ → ℝ) : Prop where
  upper : along tiny (H.y V.side d ∘ f.sampleAt j u) ≲ₐ V.spread o (f.sampleAt j u)
  lower : V.spread o (f.sampleAt j u) ≲ₐ along tiny (H.y V.side d ∘ f.sampleAt j u)
  pay : V.rad (f.sampleAt j u) * f.slotCharge j ≲ₐ along tiny (H.y V.side d ∘ f.sampleAt j u)
  height : ∃ e : Value tiny, e ≪ₐ f.baseCharge ∧
    V.up (f.sampleAt j u) ≲ₐ |V.spread o (f.sampleAt j u)| + |e|
  area : V.spread o (f.sampleAt j u) ≲ₐ areaAt f V j u

namespace Window
variable {h} (W : h.Window V l r)

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common)

variable {d : FastLabel F X} {o : Option ℕ}
include W A

theorem axisdet (hd : d ∈ fastSet F X I) (ho : AxisChoice.Order V.box.D (corner d) o)
    (hj : f.Live j) (he : i j = d.val) (hu : f.OnSlot j u)
    (hq : h.Inside l r (f.sampleAt j u)) : AxisDet f V d o j u := by
  let G := H.box V.side d
  have hn := W.near hq d hd
  rw [← Dominated.abs_left,V.width_abs,Dominated.abs_left] at hn
  obtain ⟨e,he',hz⟩ := A.fast_height G hj he hu
  obtain ⟨ht,ht'⟩ := A.fast_slot G hj he hu
  have hp := ((he'.trans (baseCharge_le A.actual j)).mul_left (mag tiny (f.sampleAt j u))).trans
    ((W.charged A hj hu hq).trans ht')
  rw [mul_comm] at hp
  obtain ⟨h₁,h₂,h₃⟩ := V.box.compare G hq.limit ho hn hz hp
  have hv := V.spread_eq o (W.rad_pos hq) (W.width_pos hq)
  have hx : along tiny (H.y V.side d ∘ f.sampleAt j u) ≲ₐ V.spread o (f.sampleAt j u) := by
    rw [hv]; exact h₁
  have hy : V.spread o (f.sampleAt j u) ≲ₐ along tiny (H.y V.side d ∘ f.sampleAt j u) := by
    rw [hv]; exact h₂
  exact ⟨hx,hy,(W.paid A hj hu hq).trans ht',
    ⟨e,he',h₃.trans (abs_sum (hx.trans (left_abs _ _)) (right_abs _ _))⟩,
    (hy.trans ht).trans (det_lower A V hj hu)⟩

end Window
end Node
end Hierarchy.Family
end STLC3
