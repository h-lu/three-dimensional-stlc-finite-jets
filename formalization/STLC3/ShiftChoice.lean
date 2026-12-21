/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type}

namespace Band
variable {B : Band E κ} {x : E} {C D u : ℝ}


def Admits (B : Band E κ) (x : ℝ → E) :=
  ∃ v : Value tiny, v ∈ Icc (along tiny (B.lo ∘ x)) (along tiny (B.hi ∘ x)) ∧
    ∀ i, along tiny (B.rate i ∘ x) - v*along tiny (B.slope i ∘ x) ≲ₐ
      along tiny (B.error i ∘ x)

variable [Finite κ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Admits.possible {x : ℝ → E} (h : B.Admits x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in tiny, B.Possible (x s,C) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨f,rfl⟩ := choose_value v
  have hh (i) : ∃ n : ℕ, ∀ᶠ s in tiny,
      |B.rate i (x s)-f s*B.slope i (x s)| ≤ (n:ℝ)*|B.error i (x s)| :=
    dominated_iff.mp (he i)
  choose n hn using hh
  obtain ⟨m,hm⟩ := Finite.bddAbove_range (fun i => (n i:ℝ))
  refine ⟨max m 1,le_max_right _ _,?_⟩
  filter_upwards [along_icc.mp hv,eventually_all.mpr hn] with s hs hs'
  exact ⟨f s,hs,fun i => (hs' i).trans (mul_le_mul_of_nonneg_right
    ((hm (mem_range_self i)).trans (le_max_left _ _)) (abs_nonneg _))⟩

variable [FiniteDimensional ℝ E] {P : ℝ × E → Prop} {M : Band (ℝ × E) κ}

/-- One constant and one definable coefficient work on all the fibres
at all sufficiently small times. The coefficient on any tame curve
(in particular a fixed-time segment) is Borel measurable. -/
theorem uniform (h : M.Definable) (hp : Rel P)
    (hs : ∀ f : ℝ → E, one.Tuple f → (∀ᶠ s in 𝓝[>] (0:ℝ), P (s,f s)) →
      M.Admits (fun s => (s,f s))) :
    ∃ (C : ℝ) (g : ℝ × E → ℝ), 1 ≤ C ∧ Func g ∧
      (∀ q : ℝ → ℝ × E, Func q → Measurable (fun t => g (q t))) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, P (s,x) → M.Fits (s,x) C (g (s,x)) := by
  obtain ⟨C,hC,he⟩ := uniform_choice hp h.possible
    (Eventually.of_forall fun _ _ _ _ _ _ hab hh => hh.mono hab)
    (fun f hf hh => (hs f hf hh).possible)
  obtain ⟨g,hg,hg'⟩ := h.choice C
  exact ⟨C,g,hC,hg,fun _ hq => hg.measurable_on_curve hq,he.mono fun _ hh _ hx =>
    hg' _ (hh _ hx)⟩

end Band
end Transport
end STLC3
