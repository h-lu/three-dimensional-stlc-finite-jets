/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

open Module
variable {ι : Type*} [Fintype ι] {j : ι ↪ Fin n} {r : Fin n}

variable [Nonempty ι]

/-- The bound with the seven exceptional directions of Lemma subh. -/
def Seven (j : ι ↪ Fin n) (r : Fin n) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∃ G : Submodule ℝ (Vary ι), Fintype.card ι ≤ finrank ℝ G + 7 ∧
      ∀ v, Active (f.dur s) v →
        F.horizontalDeriv (endpoint i X (f.start s)) (f.dur s) v = 0 →
          δ * f.common r s / longest j (f.dur s) *
            ‖G.starProjection (Times.select j v)‖^2 ≤
            F.H (f.L s) (endpoint i X (f.start s)) (f.dur s) v v

variable {f}

theorem PriceLaw.seven (h : f.PriceLaw) (j : ι ↪ Fin n) (r : Fin n)
    (hj : ∀ k, f.Live (j k)) (he : ∀ z k, f.scale z (j k) = f.scale z r) :
    f.Seven j r := by
  let R := fun z : ℝ × Vary ι => (f.vary j z.2,z.1)
  have hp := f.analytic_vary j
  have ha : AnalyticAt ℝ R 0 := (hp.comp (f := Prod.snd)
    (x := (0 : ℝ × Vary ι)) (analytic_snd _)).prod (analytic_fst _)
  have h₀ : R 0 = (f.theta,0) := by simp [R]
  have hd (k : ι) : ∃ a, PowerUnit (a+1) (fun s y => f.times (R (s,y)) (j k)) :=
    PositiveOrder.pull (hj k) (r := fun z => f.vary j z.2)
      (hp.comp (f := Prod.snd) (x := (0 : ℝ × Vary ι)) (analytic_snd _)) (by simp)
  have hh := subh (j := j) (l := fun _ => 1) (r := f.common r) (ρ := f.toll)
    (t := fun s y => f.times (R (s,y))) (q := fun s y => f.source (R (s,y)))
    (g := fun s y => f.normal (R (s,y))) (h.critical j r he)
    (f.germ.start.comp_of_eq ha h₀) (f.germ.normal.comp_of_eq ha h₀)
    (f.germ.duration.comp_of_eq ha h₀) hd
  simpa only [Seven,R,vary_zero,one_mul,dur,start,L] using hh

theorem Node.seven {a : ℕ} {I : List (Label m)} (hn : f.Node a I) (h : f.PriceLaw)
    (g : Fin B) (x : Fin (Positions.band B f.depth.val))
    (j : ι ↪ Fin n) (hj : ∀ k, f.Live (j k)) (hg : ∀ k, ∃ y, j k = hn.slot g y) :
    f.Seven j (hn.slot g x) := by
  refine h.seven j _ hj fun z k => ?_
  obtain ⟨y,hy⟩ := hg k
  rw [hy,hn.uniform g y x z]

end Hierarchy.Family
end STLC3
