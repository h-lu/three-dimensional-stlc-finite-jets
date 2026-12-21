/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixMonotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation

def Cutoff (M : Value tiny) (L : ℕ) :=
  grain^L ≲ₐ M ∧ ∀ n : ℕ, grain^n ≲ₐ M → L ≤ n

lemma Solid.cutoff {M : Value tiny} (h : Solid M) : ∃ L, Cutoff M L := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hn => Nat.find_min' h hn⟩

lemma Cutoff.bound {M : Value tiny} {L : ℕ} {p : ℝ → ℝ}
    (h : Cutoff M L) (hp : AnalyticAt ℝ p 0) (he : along tiny p ≲ₐ M) :
    along tiny p ≲ₐ grain^L := by
  by_cases hn : along tiny p = 0
  · rw [hn]; exact no_size _
  obtain ⟨k,hk,hl⟩ := bounded_order hp (by rw [mag_real]; exact abs_ne_zero.mpr hn)
  rw [mag_real,Dominated.abs_right] at hl
  rw [mag_real,Dominated.abs_left] at hk
  exact hk.trans (grain_below (h.2 _ (hl.trans he)))

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

lemma Report.admits (h : S.Report P) (hw : S.Fits w) (hc : Cutoff M L)
    (he : V.factor w i * S.atPlane (C.G i) ≲ₐ M) :
    w.Allows (V.δ w i) L (C.G i) := by
  intro k l hu
  obtain ⟨a,ha⟩ := h.entry (i,true) ⟨(k,l),hu⟩
  have h₁ := (ha.congr hw.1 hw.2).allows k l hu
  have h₂ : val a w.R w.S ≲ₐ S.atPlane (C.G i) :=
    ((hw.1.2.pow _).mul (hw.2.2.pow _)).trans
      ((h.toBasic.shows (C.G_an i) ha).size h.toBasic ha.1).2
  rw [val_wt] at h₂
  have h₃ : grain^(V.δ w i+wt w a) ≲ₐ M := by
    rw [pow_add]
    exact (h₂.mul_left _).trans he
  have h₄ := hc.2 _ h₃
  unfold PlaneWeight.level at h₁ ⊢
  omega
end Spot
end FastSector

end STLC3
