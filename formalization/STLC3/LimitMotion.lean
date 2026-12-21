/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitDirections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {t : ℕ} {a r : ℝ} {Y : Space → Space}

/-- A single segment of the limiting word. Duration is allowed to vanish. -/
structure Piece where
  q : ℝ → Space
  p : ℝ → Space
  τ : ℝ

namespace Piece
variable (D : Piece)

def pay (Y : Space → Space) (r : ℝ) := dot3 (D.p r) (Y (D.q r))

structure Laws (t : ℕ) (Y : Space → Space) : Prop where
  duration : 0 ≤ D.τ
  state : ∀ r ∈ Icc (0:ℝ) 1, AnalyticAt ℝ D.q r
  dual : ∀ r ∈ Icc (0:ℝ) 1, AnalyticAt ℝ D.p r
  x : ∀ r ∈ Icc (0:ℝ) 1, 0 < (D.q r).1
  y : ∀ r ∈ Icc (0:ℝ) 1, (D.q r).2.1 ≠ 0
  height : ∀ r ∈ Icc (0:ℝ) 1, Ground t (D.q r)
  unit : ∀ r ∈ Icc (0:ℝ) 1, (D.p r).2.2 = 1
  motion : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt D.q (D.τ • H t 0 (Y (D.q r))) r
  adjoint : ∀ r ∈ Icc (0:ℝ) 1, ∀ v, dot3 (deriv D.p r) v =
    -(D.τ * dot3 (D.p r) (fderiv ℝ Y (D.q r) (H t 0 v)))

def linked (E : Piece) := D.q 1 = E.q 0 ∧ D.p 1 = E.p 0

end Piece
end FastSector

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}
open Tame.OnStrip
variable {T : ℝ}

def piece (A : Sheet) (F : Frame) (w : PlaneWeight) (t L : ℕ) (T : ℝ) : Piece :=
  ⟨fun r => A.pos F w t L (0,r),fun r => A.cov F w L (0,r),T⟩

namespace Normalized
variable (h : A.Normalized F w t L) (D₀ : C.Model w t L i)
    (ht : Tendsto (fun s => A.τ s/s^(V.δ w i)) (tiny : Filter ℝ) (𝓝 T))
    (hs : ∀ r ∈ Icc (0:ℝ) 1, ∀ᶠ s in tiny, A.Solves (C.field i) (s,r))
include h ht hs

lemma laws (hT : 0 ≤ T) :
    (A.piece F w t L T).Laws t D₀.limit := by
  refine ⟨hT,fun r hr => (h.pos_an hr).comp (f := fun x => (0,x))
    (analyticAt_const.prod analyticAt_id),fun r hr =>
    (h.cov_an hr).comp (f := fun x => (0,x)) (analyticAt_const.prod analyticAt_id),
    h.px,h.ny,h.hz,h.hv,?_,?_⟩
  · intro r hr
    have hd := fraction_at (h.pos_an hr)
    have he := tendsto_nhds_unique_of_eventuallyEq (fraction_limit (h.pos_an hr))
      (ht.smul (tendsto_apply ((H_an t 0).continuousAt.tendsto.comp tiny_limit)
        (h.along_field D₀ hr))) (by
          filter_upwards [(fixed_limit r).eventually (h.motion D₀ hr),tiny_pos,hs r hr] with s he hp ha
          exact he hp.ne' ha)
    rw [he] at hd
    exact hd
  intro r hr v
  have hd : deriv (A.piece F w t L T).p r = fractionDr (A.cov F w L) (0,r) :=
    (fraction_at (h.cov_an hr)).deriv
  rw [hd]
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_dot (fraction_limit (h.cov_an hr)) (tendsto_const_nhds (x := v)))
    (ht.mul (tendsto_dot (h.along_cov hr) (h.along_variation D₀ hr v))).neg
  filter_upwards [(fixed_limit r).eventually (h.adjoint D₀ hr),tiny_pos,hs r hr] with s he hp ha
  exact he hp.ne' ha v

end Normalized
end Transport.Sheet

end STLC3
