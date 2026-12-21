/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialPassive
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


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {Φ Ψ Θ Ω : Knobs → Space}

def Passes (f : Family B D F i X univ K) (C : Lens V) (L : ℕ) (x z : Fin n)
    (Φ Ψ : Knobs → Space) :=
  ∀ U : (f.spot C x 1).Shifted L Φ,
    ∃ U' : (f.spot C z 0).Shifted L Ψ, Nonempty (f.Revision x z L (U.state C) (U'.state C))

def Executes (f : Family B D F i X univ K) (C : Lens V) (L : ℕ) (j : Fin n)
    (Φ Ψ : Knobs → Space) :=
  ∀ U : (f.spot C j 0).Shifted L Φ,
    ∃ U' : (f.spot C j 1).Shifted L Ψ, Nonempty (f.Retime j L (U.state C) (U'.state C))

lemma Passes.join (P : f.Passes C L x y Φ Ψ) (J : f.Executes C L y Ψ Θ)
    (Q : f.Passes C L y z Θ Ω) (hl : f.Live y) (hy : y ∈ Ioo x z)
    (hu : (f.spot C x 1).Basic) : f.Passes C L x z Φ Ω := by
  intro U
  obtain ⟨U₁,⟨A₁⟩⟩ := P U
  obtain ⟨U₂,⟨A₂⟩⟩ := J U₁
  obtain ⟨U₃,⟨A₃⟩⟩ := Q U₂
  exact ⟨U₃,A₁.join A₂ A₃ hl hy (U.small C hu)⟩

lemma Passes.empty (h : f.Adjoins x z)
    (hu : (f.spot C x 1).Basic) : f.Passes C L x z Φ Φ := by
  intro U
  obtain ⟨U',he⟩ := U.carry_link C (D := f.spot C z 0) (Record.links C h.lt h.gap).state
  exact ⟨U',Revision.empty h (U.small C hu) he⟩

end Hierarchy.Family

end STLC3
