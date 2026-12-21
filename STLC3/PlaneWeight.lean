/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Radius Tame.Preparation
variable {a b c d x y z : Value tiny}

lemma grain_index {k l : ℕ} (h : grain^k ≲ₐ grain^l) : l ≤ k :=
  le_of_not_gt fun hh => (grain_later hh).not_ge (pow_ne_zero _ grain_pos.ne') h

lemma grain_equal {k l : ℕ} (h : grain^k ≲ₐ grain^l) (g : grain^l ≲ₐ grain^k) : k = l :=
  le_antisymm (grain_index g) (grain_index h)

lemma grain_named (n : ℕ) : Named (grain^n) := (Named.analytic analyticAt_id).pow _

lemma real_order {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (hn : along tiny f ≠ 0)
    (ht : along tiny f ≪ₐ 1) :
    ∃ k : ℕ, 0 < k ∧ along tiny f ≲ₐ grain^k ∧ grain^k ≲ₐ along tiny f := by
  obtain ⟨k,hu,hl⟩ := bounded_order ha (by rw [mag_real]; exact abs_ne_zero.mpr hn)
  rw [mag_real,Dominated.abs_left] at hu
  rw [mag_real,Dominated.abs_right] at hl
  refine ⟨k,?_,hu,hl⟩
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,pow_zero] at hl
  exact ht.not_ge one_ne_zero hl

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}

structure PlaneWeight where
  x : ℕ
  y : ℕ
  positive : 0 < x
  sorted : x ≤ y

namespace PlaneWeight
variable (w : PlaneWeight)

def R := grain^w.x
def S := grain^w.y
def reflects (ν : Power) := w.x * ν.n = w.y * ν.d

lemma ypos : 0 < w.y := w.positive.trans_le w.sorted
lemma rpos : 0 < w.R := pow_pos grain_pos _
lemma spos : 0 < w.S := pow_pos grain_pos _
lemma rsmall : w.R ≪ₐ 1 := by simpa only [one_pow] using! grain_small.pow w.positive
lemma ssmall : w.S ≪ₐ 1 := by simpa only [one_pow] using! grain_small.pow w.ypos

def radTime (live : Prop) : ℕ := by
  classical
  exact if live then w.x else 0

def sideTime (o : Option ℕ) := o.elim 0 (fun k => w.y - w.x*k)
def lag (live : Prop) (o : Option ℕ) := max (w.radTime live) (w.sideTime o)

lemma live_time {live : Prop} (h : live) : w.radTime live = w.x := by simp [radTime,h]
lemma slow_time {live : Prop} (h : ¬ live) : w.radTime live = 0 := by simp [radTime,h]

lemma lower {live : Prop} (h : live) (o : Option ℕ) : w.x ≤ w.lag live o := by
  rw [lag,w.live_time h]; exact le_max_left ..

lemma side_lower (live : Prop) (k : ℕ) : w.y ≤ w.lag live (some k) + w.x*k := by
  simp only [lag,sideTime,Option.elim_some]
  omega

lemma order (live : Prop) (o : Option ℕ) :
    grain^(w.lag live o) * AxisChoice.size o w.R ≤ w.S := by
  cases o with
  | none => rw [AxisChoice.size_none,mul_zero]; exact w.spos.le
  | some k =>
    rw [AxisChoice.size_some,R,← pow_mul,← pow_add]
    exact grain_mono (w.side_lower live _)

lemma sharp (live : Prop) (o : Option ℕ) :
    w.lag live o = w.radTime live ∨
    grain^(w.lag live o) * AxisChoice.size o w.R = w.S := by
  cases o with
  | none => left; simp [lag,sideTime]
  | some k =>
    by_cases he : w.lag live (some k) = w.radTime live
    · exact .inl he
    right
    have hh : w.lag live (some k) + w.x*k = w.y := by
      simp only [lag,sideTime,Option.elim_some] at he ⊢
      omega
    rw [AxisChoice.size_some,R,← pow_mul,← pow_add,hh]
    rfl

end PlaneWeight
end FastSector

end STLC3
