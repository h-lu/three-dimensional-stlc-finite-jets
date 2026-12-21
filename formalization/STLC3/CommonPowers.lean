/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerTest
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

variable {ν : Power} {o : Option ℕ} (hν : h.Resonant V ν l r)


include hν

omit W in
lemma width_of_radius (hp : h.Inside l r P) (hq : h.Inside l r Q)
    (he : V.rad P ≲ₐ V.rad Q) : V.width P ≲ₐ V.width Q :=
  ((hν P hp).upper.trans ((he.pow _).trans (hν Q hq).lower)).root ν.pos

include A
lemma at_least_one (hp : h.Inside l r P) : ν.d ≤ ν.n := by
  by_contra! he
  have hs := (W.width_bound A hp).pow ν.d
  exact (less_power (V.rad_small hp.limit) he).not_ge
    (pow_ne_zero _ (W.rad_pos hp).ne') ((hν P hp).lower.trans hs)

lemma width_small (hp : h.Inside l r P) (hq : h.Inside l r Q)
    (he : V.rad P ≪ₐ V.rad Q) : V.width P ≪ₐ V.width Q :=
  ((hν P hp).upper.faint ((he.pow (ν.pos.trans_le (W.at_least_one A hν hp))).trans
    (hν Q hq).lower)).root

lemma spread_small (hp : h.Inside l r P) (hq : h.Inside l r Q)
    (he : V.rad P ≪ₐ V.rad Q) (o : Option ℕ) : V.spread o P ≪ₐ V.spread o Q :=
  ((W.width_small A hν hp hq he).trans (W.width_spread hq o)).add
    ((he.mul (AxisChoice.size_bound o he.weak)).trans (W.radial_spread hq o))

lemma radius_of_spread (hp : h.Inside l r P) (hq : h.Inside l r Q)
    (he : V.spread o P ≲ₐ V.spread o Q) : V.rad P ≲ₐ V.rad Q := by
  by_contra hn
  exact (W.spread_small A hν hq hp (smaller hn) o).not_ge (W.spread_pos hp o).ne' he


lemma radius_slot (hr : AxisChoice.Ready F X) (hi : i j ∈ I) (hj : f.Live j)
    (hu : f.OnSlot j u) (hv : f.OnSlot j v)
    (hp : h.Inside l r (f.sampleAt j u)) (hq : h.Inside l r (f.sampleAt j v)) :
    V.rad (f.sampleAt j u) ≲ₐ V.rad (f.sampleAt j v) := by
  by_cases hz : F.P (X.vertex (i j) 0) = 0
  · have hh := F.point_coord (X.vertex (i j) 0)
    rw [hz,A.orientation.fields A.rest] at hh
    have he : X.vertex (i j) 0 = 0 := hh.symm.trans (map_zero F.symm)
    exact (V.rad_le hp.limit).trans ((hu.travel hv he).trans (W.radius A hq))
  let d : MonotoneChart.FastLabel F X := ⟨i j,hz⟩
  have hd : d ∈ fastSet F X I := hi
  obtain ⟨o,ho⟩ := AxisChoice.order hr V.box.straight
    (v := corner (i j)) (Or.inl ⟨_,rfl⟩)
  have ha := W.axisdet A hd ho hj rfl hu hp
  have hb := W.axisdet A hd ho hj rfl hv hq
  apply W.radius_of_spread A hν hp hq (o := o)
  refine ha.lower.trans ?_
  rw [hu.eq hv (p := H.y V.side d) (H.box V.side d).D.axis]
  exact hb.upper

end Window
end Node
end Hierarchy.Family
end STLC3
