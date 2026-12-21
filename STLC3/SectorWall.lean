/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorBox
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


structure Wall (F : Frame) where
  test : State → ℝ
  level : Level F test
  regular : row F test ≠ 0

namespace Wall

lemma slope (hp : Level F p) (hr : Level F r) (c : ℝ) :
    HasFDerivAt (fun z => p z+c*r z) (fderiv ℝ p 0+c • fderiv ℝ r 0) 0 :=
  hp.analytic.differentiableAt.hasFDerivAt.add
    (hr.analytic.differentiableAt.hasFDerivAt.const_smul c)

def combine (hp : Level F p) (hr : Level F r) (w : Plane) (c : ℝ)
    (hne : row F p w+c*row F r w ≠ 0) : Wall F where
  test z := p z+c*r z
  level := by
    refine ⟨hp.analytic.fun_add (analyticAt_const.fun_mul hr.analytic),
      by simp [hp.zero,hr.zero],?_⟩
    rw [(slope hp hr c).fderiv]
    simp [hp.flat,hr.flat]
  regular := by
    intro he
    apply hne
    have hh := DFunLike.congr_fun he w
    rw [row,(slope hp hr c).fderiv] at hh
    exact hh

end Wall

namespace Box

variable (D : Box U a) (E : Box U b)

lemma ratio (w : Plane) : row F D.D.Y.T w = row F U.line w / U.line (X.vertex a 0) := by
  simp only [row,ContinuousLinearMap.comp_apply,D.longitudinal,U.line.hasFDerivAt.fderiv]

lemma wedge_ne : wedge F D.D.Y.T D.D.Y.A ≠ 0 := by
  have he : wedge F D.D.Y.T D.D.Y.A =
      wedge F (Crossing.line F U.W) D.D.Y.A / U.line (X.vertex a 0) := by
    rw [wedge,wedge,D.ratio,D.ratio]
    unfold Direction.line
    ring
  rw [he,wedge_line,D.unit]
  exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (U.line_ne _)

def wall (c : ℝ) (hc : 1+c ≠ 0) : Wall F :=
  Wall.combine D.second E.second U.W c (by simp [D.unit,E.unit,hc])

def clock : Wall F :=
  ⟨_,D.first,fun h => D.wedge_ne (by simp [wedge,h])⟩

end Box

def boundary (h : det U.W V.W ≠ 0) (c : ℝ) : Wall F :=
  Wall.combine U.level V.level V.W c (by
    simp only [Direction.line,row_line,Crossing.side_eq,det_self,mul_zero,add_zero]
    exact h)

end FastSector
end STLC3
