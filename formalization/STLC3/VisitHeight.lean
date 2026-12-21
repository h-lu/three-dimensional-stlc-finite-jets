/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitBalance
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

variable {f j}
open Tame.Preparation Scale
variable {g r : ℝ × ℝ → ℝ} {t : ℝ → ℝ}

open MonotoneChart FastSector
variable {U₀ : Direction F X} {d : FastLabel F X} (G : FastSector.Box U₀ d)

namespace Scene
variable (A : f.Scene b α μ R k)
include A


open Visit

lemma visit_plane (w : f.Visit) : mag tiny w.q ≲ₐ mag tiny (F.P ∘ w.q) := by
  refine Transport.Slot.limited (C := F.invNorm*(1+2*b)) ?_
  have ht := w.small A.actual A.width (A.penalty.trans (by linarith [b.coe_nonneg]))
  filter_upwards [ht.filter_mono tiny_le] with s hs
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  have hh := F.norm_point (F.P (w.q s)) (F.Z (w.q s))
  rw [F.point_coord] at hh
  exact hh.trans (by rw [mul_assoc,Function.comp_apply]; apply mul_le_mul_of_nonneg_left _ F.invNorm_nonneg
                     linarith [hs.1])

lemma fast_height (hj : f.Live j) (hd : i j = d.val) (ht : f.OnSlot j t) :
    ∃ e : Value tiny, e ≪ₐ f.baseCharge ∧
      Scale.along tiny (G.D.Y.Z ∘ f.sampleAt j t) ≲ₐ
        |Scale.along tiny (G.D.Y.A ∘ f.sampleAt j t)| + |e| := by
  let w := after f j
  refine ⟨Scale.along tiny w.B₀,w.early A.actual,?_⟩
  have hu := OnSlot.duration f j
  rw [ht.eq hu (p := G.D.Y.Z) (by rw [hd]; exact G.D.level),
    ht.eq hu (p := G.D.Y.A) (by rw [hd]; exact G.D.axis)]
  have ha := via (le_add_of_nonneg_right (a := |Scale.along tiny (G.D.Y.A ∘ w.q)|)
    (abs_nonneg (Scale.along tiny w.B₀)))
  exact w.read_height G A.actual after_slot hj hd
    ((((A.visit_plane w).mul_right _).trans (A.payment hj hu)).trans
      ((A.fast_slot G hj hd hu).2.trans ha)) ha
    (via (le_add_of_nonneg_left (abs_nonneg _)))

end Scene
end Hierarchy.Family
end STLC3
