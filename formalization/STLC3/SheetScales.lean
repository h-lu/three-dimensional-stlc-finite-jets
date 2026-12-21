/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight

def pos (A : Sheet) (F : Frame) (w : PlaneWeight) (t L : ℕ) (z : Domain) : Space :=
  (reduce (A.X F) w.x z,reduce (A.Y F) w.y z,reduce (A.Z F) (L-t) z)

def cov (A : Sheet) (F : Frame) (w : PlaneWeight) (L : ℕ) (z : Domain) : Space :=
  (reduce (A.P F) (L-w.x) z,reduce (A.Q F) (L-w.y) z,A.H F z)

structure Normalized (A : Sheet) (F : Frame) (w : PlaneWeight) (t L : ℕ) : Prop where
  size : w.y ≤ L
  time : t ≤ L
  x : StripOrder w.x (A.X F)
  y : StripOrder w.y (A.Y F)
  z : StripOrder (L-t) (A.Z F)
  p : StripOrder (L-w.x) (A.P F)
  q : StripOrder (L-w.y) (A.Q F)
  top : ∀ r ∈ Icc (0:ℝ) 1, AnalyticAt ℝ (A.H F) (0,r)
  px : ∀ r ∈ Icc (0:ℝ) 1, 0 < (A.pos F w t L (0,r)).1
  ny : ∀ r ∈ Icc (0:ℝ) 1, (A.pos F w t L (0,r)).2.1 ≠ 0
  hz : ∀ r ∈ Icc (0:ℝ) 1, Ground t (A.pos F w t L (0,r))
  hv : ∀ r ∈ Icc (0:ℝ) 1, A.H F (0,r) = 1

lemma scaled_order {k : ℕ} {a : Value tiny} (hk : k ≤ L) (h : grain^k * a ≲ₐ grain^L) :
    a ≲ₐ grain^(L-k) := by
  apply Dominated.cancel _ (pow_ne_zero k grain_pos.ne')
  rw [mul_comm,← pow_add,Nat.sub_add_cancel hk]
  exact h

lemma scaled_faint {k : ℕ} {a : Value tiny} (hk : k ≤ L) (h : grain^k * a ≪ₐ grain^L) :
    a ≪ₐ grain^(L-k) := by
  apply Faint.cancel _ (pow_ne_zero k grain_pos.ne')
  rw [mul_comm,← pow_add,Nat.sub_add_cancel hk]
  exact h

namespace Normalized
variable (h : A.Normalized F w t L)
include h

lemma pos_an (hr : r ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ (A.pos F w t L) (0,r) :=
  (h.x.reduced hr).prod ((h.y.reduced hr).prod (h.z.reduced hr))

lemma cov_an (hr : r ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ (A.cov F w L) (0,r) :=
  (h.p.reduced hr).prod ((h.q.reduced hr).prod (h.top r hr))

lemma pos_eq (hr : r ∈ Icc (0:ℝ) 1) : ∀ᶠ z in 𝓝 ((0:ℝ),r),
    w.zoom t L (z.1,A.pos F w t L z) = A.loc F z := by
  filter_upwards [h.x.division hr,h.y.division hr,h.z.division hr] with z hx hy hz
  simp only [PlaneWeight.zoom,pos,hx,hy,hz]
  rfl

lemma mom_eq (hr : r ∈ Icc (0:ℝ) 1) : ∀ᶠ z in 𝓝 ((0:ℝ),r),
    A.mom F z = (z.1^(L-w.x) * (A.cov F w L z).1,
      z.1^(L-w.y) * (A.cov F w L z).2.1,(A.cov F w L z).2.2) := by
  filter_upwards [h.p.division hr,h.q.division hr] with z hp hq
  simp only [cov,hp,hq]
  rfl

end Normalized
end Transport.Sheet

end STLC3
