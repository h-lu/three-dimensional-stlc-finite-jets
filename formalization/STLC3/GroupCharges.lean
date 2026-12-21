/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α μ : ℝ} {R : System.Move} {d k₀ : ℕ}
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}


namespace GroupWord
variable (G : GroupWord f κ N) {u : ℝ → ℝ} {e : κ}
open FlowWord Tame Tame.Radius Tame.OnStrip

variable (A : f.Scene b α μ R k₀)


lemma positive : 0 < G.raw.charge :=
  along_pos.mpr ((f.common_pos G.r).filter_mono tiny_le)

lemma known : one.known G.raw.ξ :=
  regular.point.call (tendsto_id.mono_left nhdsWithin_le_nhds)
    ((f.scale_analytic G.r).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

lemma pay (x : Fin N) (hu : Inside u) : G.raw.pay x u (G.raw.Y (G.l x)) =
    -along tiny (fun s => f.toll s (G.idx x)) := by
  rw [FlowWord.pay,← along_neg,along_eq]
  filter_upwards [hu,(f.segment_price _ (G.live x)).filter_mono tiny_le] with s hs hp
  change (f.segment (G.idx x)).payment (X.vertex (G.letter (G.l x))) (s,u s) = _
  rw [← G.tag]
  exact hp _ hs

lemma cost (x : Fin N) (hu : Inside u) : G.raw.pay x u (G.raw.Y (G.l x)) ≲ₐ G.raw.charge := by
  rw [G.pay x hu,Dominated.neg_left]
  exact (G.drawn (G.l x)).cost x

include A
lemma charge (x : Fin N) (hu : Inside u) : G.raw.pJ x u ≲ₐ G.raw.charge := by
  apply Dominated.trans _ ((G.drawn (G.l x)).cost x)
  apply Slot.limited (C := 1)
  filter_upwards [hu,(f.charge_small _ A.actual (G.live x) one_pos).filter_mono tiny_le,
    f.toll_pos.filter_mono tiny_le] with s hs hp ht
  rw [abs_of_pos (ht.1 _)]
  exact hp _ hs

lemma plane (x : Fin N) : G.raw.radius x ≲ₐ mag tiny (fun s => F.P (G.raw.q x 0 s)) := by
  let w := Visit.choose f (G.idx x) (g := id) (u := fun _ => 0)
    analyticAt_id rfl self_mem_nhdsWithin analyticAt_const rfl
    (f.dur_nonneg.mono fun _ hs => left_mem_Icc.mpr (hs _))
  have he : G.raw.q x 0 = w.q := by
    funext s
    simp only [raw,FlowWord.q,segment,elapsed,Pi.zero_apply,zero_mul]
    rfl
  rw [FlowWord.radius,he]
  refine Slot.limited (C := F.invNorm*(1+2*b)) ?_
  have ht := w.small A.actual A.width (A.penalty.trans (by linarith [b.coe_nonneg]))
  filter_upwards [ht.filter_mono tiny_le] with s hs
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  have hh := F.norm_point (F.P (w.q s)) (F.Z (w.q s))
  rw [F.point_coord] at hh
  exact hh.trans (by rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ F.invNorm_nonneg
                     linarith [hs.1])

end GroupWord
end Hierarchy.Family
end STLC3
