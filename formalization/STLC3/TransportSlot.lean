/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OffsetEstimates
public import STLC3.FrozenSelection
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

/-- One segment in a fixed analytic chart, together with the
parameter-dependent units that are held fixed in both derivatives. -/
structure Slot where
  A : Sheet
  F : Frame
  E : Field
  V : Field
  L : ℝ → BasisMap
  d : ℝ → ℝ
  r : ℝ → ℝ
  c : ℝ → ℝ
  w : ℝ → ℝ
  σ : ℝ → ℝ
  ξ : ℝ → ℝ

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

section Read
variable (B : Slot)

def body (s : ℝ) := B.A.linear (B.L s) (B.d s) (B.c s)
def field (W : Field) (t : ℝ → ℝ) (s : ℝ) := units (B.L s) (t s) W
def ref := B.field B.E B.r
def vel := B.field B.V B.d
def weight (s : ℝ) := s*B.w s
def span (s : ℝ) := (B.body s).τ s

def point (z : Domain) :=
  (B.body z.1).based B.F (B.ref z.1) (B.weight z.1) z

def atArc (u : ℝ → ℝ) : Site tiny :=
  ⟨fun s => B.point (path u s),along tiny B.σ,along tiny B.ξ⟩

def sample (W : Field) (t u : ℝ → ℝ) (s : ℝ) :=
  jet (B.field W t s) ((B.body s).q (path u s))
def probe (W : Field) (t : ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) (s : ℝ) :=
  jet (ad (B.ref s) (B.field W t s) k) ((B.body s).q (path u s))
def active := B.sample B.V B.d

def bend (u : ℝ → ℝ) (s : ℝ) := hessian (B.ref s) ((B.body s).q (path u s))
def curve (u : ℝ → ℝ) (s : ℝ) := hessian (B.vel s) ((B.body s).q (path u s))
def rate (u : ℝ → ℝ) (s : ℝ) := logRate (B.body s).τ (path u s) (B.weight s)
def lag (u : ℝ → ℝ) (s : ℝ) := (B.body s).offset u s (B.weight s)
def moved (u : ℝ → ℝ) := (B.atArc u).move (B.active u) (B.lag u)
def tangentRate (u : ℝ → ℝ) (s : ℝ) :=
  deriv (fun t => delta (B.body s).q (B.weight s) (follow u s (B.weight s) t)) 0

end Read

structure Regular (B : Slot) (u : ℝ → ℝ) : Prop where
  known : one.known u
  range : ∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1
  state : ∀ v ∈ Icc (0:ℝ) 1, AnalyticAt ℝ B.A.q (0,v)
  dual : ∀ v ∈ Icc (0:ℝ) 1, AnalyticAt ℝ B.A.p (0,v)
  zero : ∀ v ∈ Icc (0:ℝ) 1, B.A.q (0,v) = 0
  ref : AnalyticAt ℝ B.E 0
  vel : AnalyticAt ℝ B.V 0
  time : one.known B.A.τ
  units : ∀ᶠ s in tiny, B.d s ≠ 0 ∧ B.weight s ≠ 0 ∧ PreservesPlane B.F (B.L s)
  weight : along tiny B.w ≲ₐ 1
  short : along tiny B.span ≲ₐ 1
  solves : ∀ᶠ s in tiny, B.A.Solves B.V (path u s)
  basis : ∀ᶠ s in tiny, (B.body s).Independent B.F (B.ref s) (B.weight s) (path u s)

namespace Regular
variable (h : B.Regular u)
include h

lemma scaled : ∀ᶠ s in tiny, (B.body s).Solves (B.vel s) (path u s) := by
  filter_upwards [h.solves,h.units] with s hs hu
  exact hs.linear _ hu.1 _

lemma well : (B.atArc u).Well := h.basis.mono fun _ he => he.valid

lemma motion : (B.atArc u).Motion (B.active u) (B.bend u) (B.curve u) (B.rate u) := by
  filter_upwards [h.scaled,h.basis] with s hs hb
  refine ⟨_,_,0,?_,?_,hb.along hs⟩ <;> simp only [axisTime,zero_smul,add_zero] <;> rfl

lemma log : along tiny (B.rate u) ≲ₐ 1 := by
  have he : along tiny (B.rate u) =
      along tiny (fun s => logRate B.A.τ (path u s) (s*B.w s)) :=
    along_eq.mpr (by
      filter_upwards [h.solves,h.units] with s hs hu
      exact linear_rate hs.time hu.1 _ _ _)
  rw [he]
  exact logRate_bound h.time h.weight

lemma length : along tiny (B.lag u) ≪ₐ along tiny B.span :=
  offset_bound (A := B.body) h.known (below (along_nn.mpr
    ((h.range.filter_mono tiny_le).mono fun _ hs => hs.1))
    (along_le.mpr ((h.range.filter_mono tiny_le).mono fun _ hs => hs.2))) h.weight

lemma step : along tiny (B.lag u) ≪ₐ 1 := h.length.trans h.short

end Regular
end Slot
end Transport
end STLC3
