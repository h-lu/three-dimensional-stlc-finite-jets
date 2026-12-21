/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ColumnVector
public import STLC3.RawGlue
public import STLC3.DirectionWeights
public import STLC3.UltraNorm
public import STLC3.FreeCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale Tame.Preparation
variable {ι : Type} {a b c t M C : ℝ} {Y : ι → ℕ → ℝ → ℝ}
  {α : ℝ → ℝ} {d j : ℕ}


def Prior (Y : ι → ℕ → ℝ → ℝ) (j : ℕ) (t M : ℝ) :=
  0 ≤ M ∧ ∀ i k, k ≤ j → |Y i k t| ≤ M

structure Rows (Y : ι → ℕ → ℝ → ℝ) (d : ℕ) (α : ℝ → ℝ) (C a b : ℝ) : Prop where
  le : a ≤ b
  alpha : IntervalIntegrable α volume a b
  pos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ α t
  cost : 0 ≤ C
  regular : ∀ i j, j < d → AbsolutelyContinuousOnInterval (Y i j) a b
  stop : ∀ i, Y i d = 0
  rate : ∀ i j, j < d → ∀ᵐ t ∂volume.restrict (Icc a b),
    DifferentiableAt ℝ (Y i j) t ∧ ∀ M, Prior Y j t M →
      |deriv (Y i j) t - α t * Y i (j+1) t| ≤ C*M

def vector [Fintype ι] (Y : ι → ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  vec (fun i => Y i j t)

namespace Rows
variable (h : Rows Y d α C a b)
include h

lemma join (g : Rows Y d α C b c) : Rows Y d α C a c :=
  ⟨h.le.trans g.le,h.alpha.trans g.alpha,join_ae h.pos g.pos,h.cost,
    fun i j hj => join_ac h.le g.le (h.regular i j hj) (g.regular i j hj),h.stop,
    fun i j hj => join_ae (h.rate i j hj) (g.rate i j hj)⟩

lemma differential [Fintype ι] :
    Differential (vector Y) d α (fun _ => Fintype.card ι*C) 0 a b := by
  refine ⟨h.alpha,intervalIntegrable_const,?_,?_,?_,?_⟩
  · exact h.pos.mono fun _ ht => ⟨ht,mul_nonneg (Nat.cast_nonneg _) h.cost⟩
  · exact fun j hj => ac_vec (f := fun i => Y i j) (fun i => h.regular i j hj)
  · ext t i
    change Y i d t = 0
    rw [h.stop]
    rfl
  intro j hj
  filter_upwards [eventually_all.mpr (fun i => h.rate i j hj)] with t ht
  refine ⟨vec (fun i => deriv (Y i j) t),
    deriv_vec (f := fun i => Y i j) (fun i => (ht i).1.hasDerivAt),?_⟩
  intro M hm
  rw [Pi.zero_apply,add_zero,mul_assoc]
  apply vec_upper
  intro i
  exact (ht i).2 M ⟨(norm_nonneg _).trans (hm j le_rfl),
    fun k l hl => (vec_coord (vector Y l t) k).trans (hm l hl)⟩

end Rows

end IntervalChain
end STLC3
