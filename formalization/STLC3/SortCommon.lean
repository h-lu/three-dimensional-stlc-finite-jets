/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortAmounts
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
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

namespace Comparison
variable (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W

include A
lemma common (hg : (P.G (f.spot C x 1)) ≲ₐ M) (hh : (P.G (f.spot C z 0)) ≲ₐ M) (hd : (amountAt f C x) ≲ₐ M) (he : (entryAt f C z) ≲ₐ M) :
    (scalar tiny (P.B (i x)))*(P.G (f.spot C x 1))+(amountAt f C x) - ((scalar tiny (P.B (i z)))*(P.G (f.spot C z 0))+(entryAt f C z)) ≪ₐ M := by
  obtain ⟨J,U⟩ := W.term (i x)
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have hf := W.connection A U U' (W.large_size A U hg hd) (W.radius A hg hd) he
  have h₁ := ((W.large U).common (W.initial A).toReport W.left.mem).trans hg
  have h₂ := ((W.small U').common (W.final A).toReport W.right.mem).trans hh
  unfold amountAt entryAt
  convert (h₁.reverse.add hf).add h₂ using 1
  ring

lemma curved (hb : 1 < P.b) (hg : (P.G (f.spot C x 1)) ≲ₐ M) (hh : (P.G (f.spot C z 0)) ≲ₐ M)
    (hd : (amountAt f C x) ≲ₐ M) (he : (entryAt f C z) ≲ₐ M) :
    Slack ((scalar tiny (P.B (i z)))*(P.G (f.spot C z 0))) ((scalar tiny (P.B (i x)))*(P.G (f.spot C x 1))) M := by
  obtain ⟨J,U⟩ := W.term (i x)
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have hf := W.sort_height A U U' (W.large_size A U hg hd) (W.radius A hg hd) he
  have h₁ := ((W.large U).curvature (W.initial A).toReport W.left.mem).trans hg
  have h₂ := ((W.small U').curvature (W.final A).toReport W.right.mem).trans hh
  have ht : (0:ℝ) < P.b-1 := sub_pos.mpr (by exact_mod_cast hb)
  exact (hf.adjust h₂ h₁).cancel (scalar_pos.mpr ht) (scalar_lower ht.ne')

lemma fee_error (hg : (P.G (f.spot C x 1)) ≲ₐ M) (hh : (P.G (f.spot C z 0)) ≲ₐ M) (hd : (amountAt f C x) ≲ₐ M) (he : (entryAt f C z) ≲ₐ M)
    (h₁ : (P.G (f.spot C x 1)) ≪ₐ M) (h₂ : (P.G (f.spot C z 0)) ≪ₐ M) : (amountAt f C x)-(entryAt f C z) ≪ₐ M := by
  have hc := W.common A hg hh hd he
  rw [add_sub_add_comm] at hc
  have ht := (Faint.unit_mul (scalar_size tiny (P.B (i x))) h₁).sub
    (Faint.unit_mul (scalar_size tiny (P.B (i z))) h₂)
  simpa only [add_sub_cancel_left] using hc.sub ht
end Comparison
end Node
end Hierarchy.Family

end STLC3
