/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

variable {l r x y : ℝ → ℝ} {M H J K T : Value tiny}

namespace Checked
variable (h : B.Checked Y d n)
include h

lemma duration : 0 < along tiny B.span := along_pos.mpr (h.time.filter_mono tiny_le)

lemma smooth_speed : Smooth B.speed := by
  filter_upwards [h.all.filter_mono tiny_le] with s hs v hv
  have g := hs v hv
  exact (g.coefficient (W := B.V) (t := B.d) g.solves.field).differentiableAt

lemma smooth_coefficient (i : κ) : Smooth (B.coefficient (Y i) (d i)) := by
  filter_upwards [h.all.filter_mono tiny_le,(h.fields (d i) (h.analytic i)).filter_mono tiny_le]
    with s hs he v hv
  exact ((hs v hv).coefficient (he v hv)).differentiableAt

lemma smooth_S : Smooth B.S := by
  filter_upwards [h.all.filter_mono tiny_le,h.speed.filter_mono tiny_le] with s hs he v hv
  exact ((hs v hv).S (he v hv).ne').differentiableAt

lemma smooth_P : Smooth B.P :=
  (h.all.filter_mono tiny_le).mono fun _ hs v hv => (hs v hv).P.differentiableAt

lemma smooth_Z (i : κ) (k : ℕ) : Smooth (B.Z (Y i) (d i) k) := by
  filter_upwards [h.all.filter_mono tiny_le,(h.fields (d i) (h.analytic i)).filter_mono tiny_le]
    with s hs he v hv
  exact ((hs v hv).Z k (he v hv)).differentiableAt

lemma change_P (hu : Inside u) :
    observe u (B.slope B.P) = -observe u (B.Z B.V B.d 0) := by
  apply along_eq.mpr
  filter_upwards [h.all.filter_mono tiny_le,hu] with s hs he
  exact B.slope_eq (hs _ he).nonzero (hs _ he).P

lemma stable (hs : along tiny B.span ≪ₐ 1) (p : Range l r)
    (hx : Between l r x) (hy : Between l r y) :
    observe y B.speed - observe x B.speed ≪ₐ observe x B.speed :=
  p.stable h.duration hs h.smooth_speed (fun _ hu => h.relative (p.inside hu)) hx hy

lemma spread (hs : along tiny B.span ≪ₐ 1) (p : Range l r)
    (i : κ) (hx : Between l r x) (hy : Between l r y) :
    observe y (B.coefficient (Y i) (d i)) - observe x (B.coefficient (Y i) (d i)) ≲ₐ
      B.elapsed l r * (observe l B.speed + |observe x (B.coefficient (Y i) (d i))|) := by
  refine p.propagate h.duration hs (h.smooth_coefficient i) (h.moving p.left).le ?_ hx hy
  intro u hu
  have ha := h.variation i (p.inside hu)
  have hp := (h.moving p.left).le
  have hn := abs_nonneg (observe u (B.coefficient (Y i) (d i)))
  exact ha.take ((h.stable hs p p.start hu).close.1.trans (Scale.first hp hn)) (Scale.last hp hn)

lemma integral (hs : along tiny B.span ≪ₐ 1) (p : Range l r)
    (hh : 0 ≤ H) (hj : 0 ≤ J)
    (hS : ∀ u, Between l r u → observe u B.S ≲ₐ H)
    (hP : ∀ u, Between l r u → observe u B.P ≲ₐ J) :
    observe r B.P - observe l B.P ≲ₐ
      B.elapsed l r * (observe l B.speed * H + (J + along tiny B.ξ)) := by
  refine p.difference h.duration h.smooth_P ?_ p.start p.stop
  intro u hu
  have hm := mul_nonneg (h.moving p.left).le hh
  have hξ : 0 ≤ along tiny B.ξ := h.start.core.pos.le
  have hn := add_nonneg hj hξ
  rw [h.change_P (p.inside hu),Dominated.neg_left]
  apply (h.paired (p.inside hu)).take
  · exact ((h.stable hs p p.start hu).close.1.mul (Dominated.abs_left.mpr (hS u hu))).trans
      (Scale.first hm hn)
  exact (((Dominated.abs_left.mpr (hP u hu)).trans (Scale.first hj hξ)).add
    (Scale.last hj hξ)).trans (Scale.last hm hn)


lemma shift (hs : along tiny B.span ≪ₐ 1) (p : Range l r)
    (hh : 0 ≤ H) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (hS : ∀ u, Between l r u → observe u B.S ≲ₐ H)
    (hP : ∀ u, Between l r u → observe u B.P ≲ₐ J)
    (hY : ∀ u, Between l r u → observe u (B.Z B.V B.d 1) ≲ₐ K) :
    observe r B.S - observe l B.S ≲ₐ
      B.elapsed l r * (H + (K + along tiny B.ξ/observe l B.speed + J)/along tiny B.σ) := by
  refine p.difference h.duration h.smooth_S ?_ p.start p.stop
  intro u hu
  have ha := h.moving p.left
  have hb := h.moving (p.inside hu)
  have ht : 0 < along tiny B.ξ := h.start.core.pos
  have hn := div_nonneg ht.le ha.le
  have hd : along tiny B.ξ / observe u B.speed ≲ₐ along tiny B.ξ / observe l B.speed := by
    have he := ((h.stable hs p p.start hu).close.2.mul_left
      (along tiny B.ξ / observe u B.speed)).right (observe l B.speed)
    rw [div_mul_cancel₀ _ hb.ne',mul_div_cancel_right₀ _ ha.ne'] at he
    exact he
  have hg := add_nonneg hk hn
  have hm := div_nonneg (add_nonneg hg hj) (show 0 < along tiny B.σ from h.start.core.lower).le
  apply (h.flow (p.inside hu)).take
  · exact (Dominated.abs_left.mpr (hS u hu)).trans (Scale.first hh hm)
  apply Dominated.trans _ (Scale.last hh hm)
  apply Dominated.right
  exact ((((Dominated.abs_left.mpr (hY u hu)).trans (Scale.first hk hn)).add
    (hd.trans (Scale.last hk hn))).trans (Scale.first hg hj)).add
      ((Dominated.abs_left.mpr (hP u hu)).trans (Scale.last hg hj))

end Checked
end Slot
end Transport
end STLC3
