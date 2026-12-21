/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiveNeighbors
public import STLC3.PortionCut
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
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}


lemma toll_scale (h : ∀ z, f.scale z j = f.scale z r) :
    along tiny (fun s => f.toll s j) =
      along tiny (f.common r)*scalar tiny (f.coeff j * f.theta j) := by
  rw [← along_const,← along_mul,along_eq]
  apply Eventually.filter_mono tiny_le
  filter_upwards [(vertical f.theta).eventually f.actual_eq,self_mem_nhdsWithin] with s hs he
  rw [toll,hs he,h,common]

/-- Identification of a portion with a consecutive series of nonempty
positions at the same price scale in the actual minimizing family. -/
structure Drawn (f : Family B D F i X univ K) (G : Portion κ N) (r : Fin n) where
  idx : Fin N → Fin n
  order : StrictMono idx
  live : ∀ x, f.Live (idx x)
  gap : ∀ x y : Fin N, x.val+1 = y.val →
    ∀ j, idx x < j → j < idx y → ¬ f.Live j
  group : ∀ x z, f.scale z (idx x) = f.scale z r
  χ : Field
  ψ : Field
  coordinates : Transport.Coordinates χ ψ 0
  zero : χ 0 = 0
  vertical : f.covector 0 (fderiv ℝ ψ 0 (G.F.point 0 1)) ≠ 0
  state : ∀ x, G.A x = (f.segment (idx x)).convertSheet χ ψ 1 1
  chart : ∀ x, Relates χ 0 (X.vertex (i (idx x))) (G.Y (G.l x))
  field : ∀ a, AnalyticAt ℝ (G.Y a) 0
  units : ∀ᶠ s in tiny, G.L s (G.F.point 0 1) = G.c s • G.F.point 0 1
  positive : 0 < along tiny G.c
  size : ∀ a, 0 < along tiny (G.d a) ∧ along tiny (G.d a) ≲ₐ 1
  price : along tiny G.ξ = along tiny G.c * along tiny (f.common r)

namespace Drawn
variable (H : Drawn f G r)

def line (z : State) := fderiv ℝ H.ψ (H.χ z) (G.F.point 0 1)
def left (x : Fin N) := Visit.after f (H.idx x)
def mapAt (x : Fin N) (s : ℝ) :=
  (G.L s).toContinuousLinearMap.comp (fderiv ℝ H.χ ((H.left x).q s))

lemma line_analytic : AnalyticAt ℝ H.line 0 :=
  analytic_eval (H.coordinates.fromChart.fderiv.comp H.coordinates.toChart) analyticAt_const

lemma nonzero : f.covector 0 (H.line 0) ≠ 0 := by
  rw [line,H.zero]
  exact H.vertical

lemma neighbors (he : x.val+1 = y.val) : f.Adjoins (H.idx x) (H.idx y) :=
  ⟨H.order (by omega),H.live x,H.live y,H.gap x y he⟩

include H in
lemma reduced : IntervalChain.Reduced G.l := by
  intro x y he hl
  have hl' := H.chart x
  rw [hl] at hl'
  have hh : X.vertex (i (H.idx x)) =ᶠ[𝓝 (0:State)] X.vertex (i (H.idx y)) := by
    filter_upwards [H.coordinates.near,hl'.eq,(H.chart y).eq] with z hu h₁ h₂
    rw [← hu.cancel (X.vertex _ _),h₁,← h₂,hu.cancel]
  have hj := H.neighbors he
  obtain ⟨s,hq,hp,hv,ht⟩ := ((H.left x).q_limit.eventually hh |>.and
    ((H.left x |>.slot_price after_slot hj.before).and
      (((H.left x).slot_price (after_next hj.lt hj.gap) hj.next).and f.toll_strict))).exists
  rw [hq] at hp
  exact (ht hj.lt).ne (neg_injective (hp.symm.trans hv))

include H in
lemma linked : G.Linked := by
  intro x y he
  have h := H.neighbors he
  rw [H.state,H.state]
  filter_upwards [f.common_endpoint _ h.lt h.gap] with s ⟨hq,hp⟩
  simp only [Sheet.convertSheet,hq,hp,and_self]

lemma cost (x : Fin N) : along tiny (fun s => f.toll s (H.idx x)) ≲ₐ along tiny (f.common r) := by
  rw [toll_scale (H.group x)]
  exact (same _).mul_bound (scalar_size ..)

end Drawn
end Hierarchy.Family
end STLC3
