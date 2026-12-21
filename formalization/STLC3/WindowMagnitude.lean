/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowReadings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord

def Attains (h : f.Node a I) (C : Lens V) (w : PlaneWeight) (l r L : ℕ) :=
  ∃ j, h.Present l r j ∧ ∃ ρ ∈ Icc (0:ℝ) 1,
    grain^L ≲ₐ w.R * arc ((f.record C j).P F) ρ ∨
    grain^L ≲ₐ w.S * arc ((f.record C j).Q F) ρ

def Reaches (I : List (Label m)) (C : Lens V) (w : PlaneWeight) (L : ℕ) :=
  ∃ d ∈ I, ∃ k l, w.level (V.δ w d) k l = L ∧ Taylor.cell (C.G d) k l ≠ 0

structure Magnitude (h : f.Node a I) (C : Lens V) (w : PlaneWeight) (l r A₀ L : ℕ) : Prop where
  width : w.y ≤ L
  cost : L ≤ A₀
  height : ∀ d ∈ I, w.Allows (V.δ w d) L (C.G d)
  control : ∀ j, h.Present l r j → ∀ ρ ∈ Icc (0:ℝ) 1, (f.record C j).Bounds F w L ρ
  hit : L = A₀ ∨ Reaches I C w L ∨ h.Attains C w l r L

lemma from_minimum {x n : ℕ} {u : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ u (0,ρ))
    (hm : ∀ k, grain^k ≲ₐ grain^x * arc u ρ → n ≤ k) :
    grain^x * arc u ρ ≲ₐ grain^n := by
  by_cases hz : arc u ρ = 0
  · rw [hz,mul_zero]; exact no_size _
  have hh := Sheet.slice_an ha
  obtain ⟨k,hu,hl⟩ := bounded_order hh (by rw [mag_real]; exact abs_ne_zero.mpr hz)
  rw [mag_real,Dominated.abs_right] at hl
  rw [mag_real,Dominated.abs_left] at hu
  have he := hm (x+k) (by rw [pow_add]; exact hl.mul_left _)
  exact (hu.mul_left _).trans (by rw [← pow_add]; exact grain_below he)

lemma q_small (f : Family B D F i X univ K) (j : Fin n) (C : Lens V) (ρ : ℝ) :
    arc ((f.record C j).Q F) ρ ≲ₐ 1 := by
  have ha : AnalyticAt ℝ ((f.record C j).Q F) (0,ρ) :=
    Sheet.eval_an (Record.dual f C j ρ) _
  rw [← Dominated.abs_left,arc,← mag_real]
  exact mag_limit ((Sheet.slice_an ha).continuousAt.tendsto.comp tiny_limit)

lemma Reaches.bound (he : Reaches I C w L) (hr : AxisChoice.Ready F X) : w.y ≤ L := by
  obtain ⟨d,_,k,l,rfl,hh⟩ := he
  exact (C.transverse_bound hr w d).2 _ _ hh

lemma Attains.bound (he : h.Attains C w l r L) (W : h.Weighted V ν l r w)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X) : w.y ≤ L := by
  obtain ⟨j,hj,ρ,hρ,hp|hq⟩ := he
  · exact grain_index (hp.trans (W.record_p C A hc hr hj hρ))
  exact grain_index (hq.trans ((same w.S).mul_bound (q_small _ _ _ _)))

end Node
end Hierarchy.Family

end STLC3
