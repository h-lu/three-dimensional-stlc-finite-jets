/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisAbsorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

namespace Box
variable (D : Box U a)
open Tame.Preparation Scale

variable (G : Box U b) {n : ℕ} {β : ℝ} {e : Space}

variable {Q : ℝ → State} {o : Option ℕ} {M : Value tiny}


lemma compare (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0))
    (ho : AxisChoice.Order D.D (corner b) o)
    (hy : Scale.along tiny (D.D.Y.A ∘ Q) ≲ₐ Scale.along tiny (G.D.Y.A ∘ Q))
    (hv : Scale.along tiny (G.D.Y.Z ∘ Q) ≲ₐ |Scale.along tiny (G.D.Y.A ∘ Q)| + |M|)
    (he : M * mag tiny Q ≪ₐ Scale.along tiny (G.D.Y.A ∘ Q)) :
    let r := Scale.along tiny (D.D.Y.T ∘ Q)
    let t := |Scale.along tiny (D.D.Y.A ∘ Q)| + |r * AxisChoice.size o r|
    Scale.along tiny (G.D.Y.A ∘ Q) ≲ₐ t ∧ t ≲ₐ Scale.along tiny (G.D.Y.A ∘ Q) ∧
    Scale.along tiny (D.D.Y.Z ∘ Q) ≲ₐ |Scale.along tiny (G.D.Y.A ∘ Q)| + |M| := by
  obtain ⟨ha,hb,hz⟩ := D.axis_estimate G ht ho
  obtain ⟨p,q,hp,hq,ht'⟩ := D.off_y G ht
  obtain ⟨d,j,hd,hj,hu'⟩ := D.off_z G ht
  obtain ⟨hh,hl,hu⟩ := compare_axes hy (hz.trans hb) hv he (mag_small.mpr ht)
    hp hq hd hj ht' hu'
  exact ⟨hh.trans (abs_sum (left_abs _ _) (ha.trans (right_abs _ _))),
    abs_sum hy (hb.trans hl),hu⟩

end Box
end FastSector


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

variable {H : Fan F X} {M : Set (FastLabel F X)}

namespace View
variable (V : View H)
open Fan

open Scale Tame.Preparation
variable {Q : ℝ → State}

variable {o : Option ℕ} {N : Value tiny}

def radialOrder (o : Option ℕ) (Q : ℝ → State) := AxisChoice.size o (V.rad Q)

def spread (o : Option ℕ) (Q : ℝ → State) := V.width Q + V.rad Q * V.radialOrder o Q

lemma spread_eq (o : Option ℕ) (hx : 0 < V.rad Q) (hy : 0 < V.width Q) :
    let r := Scale.along tiny (V.X₁ ∘ Q)
    V.spread o Q = |Scale.along tiny (V.Y₁ ∘ Q)| + |r * AxisChoice.size o r| := by
  have hx' := V.rad_abs Q
  have hy' := V.width_abs Q
  rw [abs_of_pos hx] at hx'
  rw [abs_of_pos hy] at hy'
  dsimp only [spread,radialOrder]
  rw [hx',hy',abs_mul]
  cases o <;> simp only [AxisChoice.size_some,AxisChoice.size_none,abs_zero,abs_pow]

def π := Crossing.plane V.x V.y

lemma π_an : AnalyticAt ℝ V.π 0 := plane_an V.first.analytic V.second.analytic

lemma π_flat : fderiv ℝ V.π 0 (F.point 0 1) = 0 := V.first.flat_pair V.second

lemma π_area : Turn.area F (fderiv ℝ V.π 0) ≠ 0 :=
  (V.first.area_pair V.second).trans_ne V.oriented

end View
end FastSector
end STLC3
