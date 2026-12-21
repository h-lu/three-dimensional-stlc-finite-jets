/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StationaryDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {l u h a b c w x y z t s k M : ℝ} {f g : ℝ → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} {U : Ultrafilter α}

variable {W : Field E}

/-- The space variables in a time slice are ordered as (Z,X).
Time is translated so the selected centre is zero. -/
structure Row where
  a : ℝ → Pair → ℝ
  f : ℝ → Pair → ℝ
  g : ℝ → Pair → ℝ
  A : ℝ → ℝ
  H : ℝ → ℝ
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  fee : ℝ

namespace Row
variable (D : Row)

def drive (t x : ℝ) := deriv D.A t * D.f t (D.H t,x) - D.a t (D.H t,x)
def margin (t x : ℝ) := deriv D.H t * D.f t (D.H t,x) - D.g t (D.H t,x)
def L (t : ℝ) := D.drive t (D.A t)
def d (t : ℝ) := D.margin t (D.A t)
def band (t : ℝ) := Icc (D.lo t) (D.hi t)
def width (t : ℝ) := D.hi t - D.lo t
def K (t : ℝ) := slope (D.f t) (D.g t) D.fee

end Row

/-- Auxiliary graph and critical position in the signed height
coordinate. No derivative of the given height occurs in these data. -/
structure Track extends Row where
  B : ℝ → ℝ
  C : Pair → ℝ

namespace Track
variable (D : Track)

def gap := D.H 0 - D.B 0
def lift (p : Pair) := D.B p.1 + D.gap*(1+p.2)
def point (p : Pair) : Pair := (D.lift p,D.C p)
def clock (p : Pair) := D.f p.1 (D.point p)
def speed (p : Pair) := D.a p.1 (D.point p)
def rate (p : Pair) := D.toRow.K p.1 (D.point p)
def grad (p : Pair) :=
  deriv (fun x => D.toRow.K p.1 (D.lift p,x)) (D.C p)

def F := D.clock 0
def offset (t : ℝ) := D.H t - D.B t
def ref (t : ℝ) := (D.H t - D.B t - D.gap)/D.gap
def target (t : ℝ) := D.C (t,D.ref t)

lemma gap_eq : D.gap = D.offset 0 := rfl

@[simp] lemma ref_zero : D.ref 0 = 0 := by simp [ref,gap]
@[simp] lemma lift_zero : D.lift 0 = D.H 0 := by simp [lift,gap]

lemma derivative (p : Pair) (hd : DifferentiableAt ℝ D.C p)
    (hf : DifferentiableAt ℝ (D.f p.1) (D.point p))
    (hg : DifferentiableAt ℝ (D.g p.1) (D.point p)) (hn : D.clock p ≠ 0)
    (hs : D.grad p = 0) :
    D.clock p * deriv (fun v => D.rate (p.1,v)) p.2 =
      D.gap * (vertical (D.g p.1) (D.point p) -
        D.rate p * vertical (D.f p.1) (D.point p)) := by
  have h₀ : HasDerivAt (fun v => D.lift (p.1,v)) D.gap p.2 := by
    simpa [lift] using ((((hasDerivAt_id' p.2).const_add 1).const_mul D.gap).const_add (D.B p.1))
  have h₁ : DifferentiableAt ℝ (fun v => D.point (p.1,v)) p.2 :=
    h₀.differentiableAt.prodMk (hd.comp (f := fun v => (p.1,v)) p.2
      ((analyticAt_const.prod analyticAt_id).differentiableAt))
  exact stationary_identity (p := fun v => D.point (p.1,v)) (k := D.fee)
    hf hg hn hs h₁ h₀.deriv

end Track

namespace Search.Pivot
variable {D : Search α E} (P : D.Pivot W U)

/-- Repackage the selected family in centred coordinates. -/
def track (A : α → ℝ × ℝ → ℝ) (i : Grid α) : Track where
  a t p := W.a (((param D.p i, centre i+t),p.1),p.2)
  f t p := W.f (((param D.p i, centre i+t),p.1),p.2)
  g t p := W.g (((param D.p i, centre i+t),p.1),p.2)
  A t := localize A (i,t)
  H t := localize D.H (i,t)
  lo t := localize D.L (i,t)
  hi t := localize D.R (i,t)
  fee := W.fee (param D.p i)
  B t := P.base (i,t)
  C p := P.level (i,p)

lemma track_gap (A : α → ℝ × ℝ → ℝ) (i : Grid α) :
    (P.track A i).gap = P.offset i := by
  simp [Track.gap,track,localize,base,position,centre,offset,Preparation.gap,observe]

lemma track_lift (A : α → ℝ × ℝ → ℝ) (i : Grid α) (p : Pair) :
    (P.track A i).lift p = (P.location (i,p)).2 := by
  rw [Track.lift,P.track_gap]; rfl

end Search.Pivot
end Comparison
end STLC3
