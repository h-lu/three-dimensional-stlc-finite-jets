/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Fan

def degrees (H : Fan F X) :=
  range (fun q : (Σ v : View H, Lens v) × Label m => PlaneWeight.degree (q.1.2.G q.2))

def maxDegree (H : Fan F X) := sSup H.degrees

lemma le_maxDegree (C : Lens V) (i : Label m) :
    PlaneWeight.degree (C.G i) ≤ H.maxDegree :=
  le_csSup (finite_range _).bddAbove ⟨(⟨V,C⟩,i),rfl⟩

def bands (H : Fan F X) (k : ℕ) := spaced 3 (spaced (Mode.cutBound (Label m) H.maxDegree) k)

end Fan
end FastSector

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
open MonotoneChart PlaneWeight
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable (Z : h.Blowup A C w l r t L p)
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode


structure Band (c e : ℕ) (T : Set ℝ) : Prop where
  lower : l ≤ c
  upper : e ≤ p.val
  clear : ∀ j, h.Present c e j → j ∉ Z.exceptions
  reg : Regular Z.mode (w.ratio w.y) (w.ratio L) T
  mem : ∀ j, h.Present c e j → ∀ x ∈ Icc (0:ℝ) 1, (Z.point j x).1 ∈ T

lemma degree_bound (d : Label m) : (Z.mode d).G.natDegree ≤ H.maxDegree := by
  by_cases hd : d ∈ I
  · rw [Z.mode_eq hd]
    exact (Z.model d hd).degree_le.trans (Fan.le_maxDegree C d)
  simp [mode,hd]

theorem band {q : ℕ} (ht : GroupLimit X D B) (hs : l + H.bands q ≤ p.val) :
    ∃ c T, Z.Band c (c+q) T := by
  obtain ⟨u,hu,hu',hm⟩ := Present.no_points h _ Z.exceptions_le _ hs
  obtain ⟨v,hv,hv',hx⟩ := Z.without_points ht hu hu' _
    (cuts_bound Z.degree_bound (w.ratio w.y) (w.ratio L)) q le_rfl
  have hl := hu.trans hv
  have hr : v+q ≤ p.val := hv'.trans hu'
  exact ⟨v,Z.extent v (v+q),hl,hr,fun _ hj => hm _ (hj.extend hv hv'),
    regular_of_avoid (w.ratio_pos w.ypos) (Z.connected _ _) hx,fun _ hj _ => Z.within hl hr hj⟩

end Blowup
end Node
end Hierarchy.Family

end STLC3
