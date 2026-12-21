/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveColumn
public import STLC3.WeightedRate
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

variable {D : ℝ → ℝ}

open IntervalChain
variable {a₀ y T ε θ m : ℝ → ℝ} {A : κ → ℝ}


lemma limited {p q : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ s in tiny, |p s| ≤ C*|q s|) :
    along tiny p ≲ₐ along tiny q := by
  have he : |along tiny p| ≤ scalar tiny C * |along tiny q| := by
    rw [← along_abs,← along_abs,← along_const,← along_mul]
    exact along_le.mpr h
  exact (via he).trans ((scalar_size _ _).unit_mul (Dominated.abs_left.mpr (same _)))

structure PositiveRun (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ) (D : ℝ → ℝ)
    (n : ℕ) (a₀ : ℝ → ℝ) where
  active : κ
  reference : κ
  velocity : Y active = B.V
  time : d active = B.d
  base : Y reference = B.E
  unit : d reference = B.r
  C : ℝ
  L : ℝ
  M : ℝ
  R : κ → ℝ
  g : Domain → ℝ
  valid : ∀ᶠ s in tiny, B.Effective Y d D n C L M R g s

namespace PositiveRun
variable (H : B.PositiveRun Y d D n a₀)

def Z (_ : B.PositiveRun Y d D n a₀) (s : ℝ) (i : κ) := B.column s (a₀ s) (Y i) (d i)
def P (_ : B.PositiveRun Y d D n a₀) (s : ℝ) (i : κ) := B.pull s (a₀ s) (B.pay (Y i) (d i))
def ζ (_ : B.PositiveRun Y d D n a₀) (s : ℝ) := B.ξ s * D s
def α (s : ℝ) := B.pull s (a₀ s) H.g
def stop (_ : B.PositiveRun Y d D n a₀) (s : ℝ) := a₀ s + B.span s
def rows (A : κ → ℝ) (ε : ℝ → ℝ) := weighted n A H.Z H.P H.ζ ε

lemma reference_pay (s y : ℝ) :
    H.P s H.reference y = B.P (s,B.fraction s (a₀ s) y) := by
  rw [P,H.base,H.unit]
  rfl

lemma active_Z (s y : ℝ) :
    H.Z s H.active 0 y = B.Z B.V B.d 0 (s,B.fraction s (a₀ s) y) := by
  rw [Z,H.velocity,H.time]
  rfl

lemma analytic (s : ℝ) (h : B.Effective Y d D n H.C H.L H.M H.R H.g s)
    {x : ℝ} (hx : x ∈ Icc (a₀ s) (H.stop s)) (i : κ) :
    AnalyticAt ℝ (H.P s i) x ∧ ∀ k, AnalyticAt ℝ (H.Z s i k) x := by
  have hu := B.fraction_mem _ _ h.pos hx
  have hh := h.all _ hu
  have hv := h.fields _ hu i
  refine ⟨?_,fun k => B.column_analytic _ _ k _ rfl hh hv⟩
  have hp := analytic_eval hh.basis.dual (hv.comp hh.basis.state)
  have hd : AnalyticAt ℝ (fun t => (s,B.fraction s (a₀ s) t)) x :=
    analyticAt_const.prod (B.fraction_analytic s (a₀ s) x)
  exact hp.comp_of_eq hd rfl

lemma pay_bound (i : κ) (hy : along tiny y ∈ Icc (along tiny a₀) (along tiny H.stop)) :
    along tiny (fun s => deriv (H.P s i) (y s)) ≲ₐ
      |along tiny (fun s => H.P s i (y s))| + |along tiny (fun s => H.Z s i 0 (y s))| +
      |along tiny (fun s => H.Z s H.active 0 (y s))| +
      (|along tiny (fun s => H.P s H.reference (y s))| + along tiny H.ζ) := by
  simp only [← along_abs,← along_add]
  apply limited (C := H.R i)
  filter_upwards [H.valid,along_icc.mp hy] with s hs hx
  have hu := B.fraction_mem _ _ hs.pos hx
  have hd := ((hs.all _ hu).pay (hs.fields _ hu i)).differentiableAt
  rw [H.reference_pay,H.active_Z,P,B.pull_deriv _ _ hd]
  exact hs.flow i _ hu

end PositiveRun
end Slot
end Transport
end STLC3
