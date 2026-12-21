/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RescaleGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


lemma Boundaries.head (h : Boundaries N u v) (rev : Bool) :
    headAt rev u v ∈ Icc (0:ℝ) N := by
  cases rev; exact ⟨h.1,h.2.1.trans h.2.2⟩; exact ⟨h.1.trans h.2.1,h.2.2⟩

lemma Boundaries.tail (h : Boundaries N u v) (rev : Bool) :
    tailAt rev u v ∈ Icc (0:ℝ) N := by
  cases rev; exact ⟨h.1.trans h.2.1,h.2.2⟩; exact ⟨h.1,h.2.1.trans h.2.2⟩

lemma Confined.reparam (h : Confined N p₀) (hz : Zoom σ) :
    Confined N (fun y => p₀ (σ y)) := fun _ he => hz.tends.eventually (h _ he)

lemma Parts.reparam (h : Parts X L N p₀ τ ξ) (hz : Zoom σ) :
    Parts X L N (fun y => p₀ (σ y)) (fun y => τ (σ y)) (fun y => ξ (σ y)) := by
  intro j hj
  rcases h j hj with hs|⟨i,hi,hf⟩
  · exact .inl (hz.tends.eventually hs)
  exact .inr ⟨i,hi,hz.tends.eventually hf⟩

def AtVisit (F : Frame) (a : ℝ) (N : ℕ) (p : ℝ → ℝ → State) (s : ℝ → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), s r ∈ Icc (0:ℝ) N ∧ Visit F a (p r (s r))

def radialAt (F : Frame) (p : ℝ → ℝ → State) (s : ℝ → ℝ) (r : ℝ) :=
  Y F (p r (s r))

lemma AtVisit.zoom (he : AtVisit F a N p₀ s₀) (hp : KnownCurve p₀)
    (hb : Confined N p₀) (hs : one.known s₀) : Zoom (radialAt F p₀ s₀) := by
  have ht := (Y F).continuous.continuousAt.tendsto.comp
    (hb.small (f := s₀) (he.mono fun _ h => h.1))
  rw [map_zero] at ht
  exact zoom_iff (hp.at_time hs (Y F)) ht (he.mono fun _ h => h.2.2)

/-- Comparison information at every visit, including error and
distance exponents expressed in that visit's own radius. -/
structure AtVisits (X : System m) (F : Frame) (a : ℝ) (P : State → ℝ → Prop)
    (t : ℝ) (k n N : ℕ) (p : ℝ → ℝ → State) (ξ : ℝ → ℝ) : Prop where
  seen : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, Visit F a (p r s) →
    ξ r ≤ Y F (p r s)^2 ∧ ∀ w ∈ Icc (0:ℝ) N, Seen X P t k n (Y F (p r s)) (p r w)
  angle : ∀ s, AtVisit F a N p s → Tangent F a (radialAt F p s) (fun r => p r (s r))

def startRadius (F : Frame) (p : ℝ → ℝ → State) (u v : ℝ → ℝ) (rev : Bool) :=
  radialAt F p (fun r => headAt rev (u r) (v r))

def endRadius (F : Frame) (p : ℝ → ℝ → State) (u v : ℝ → ℝ) (rev : Bool) :=
  radialAt F p (fun r => tailAt rev (u r) (v r))

namespace SelectedArc
variable (h : SelectedArc F a rev N p₀ G u' v')
include h

lemma visits (west : Bool) :
    AtVisit F a N p₀ (fun r => headAt west (u' r) (v' r)) := by
  obtain ⟨c,_,hc⟩ := h.2.2
  exact hc.mono fun _ e => ⟨e.1.head west,e.2.1.head west⟩

lemma change (hg : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < G r) (west : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      let x := startRadius F p₀ u' v' west r
      let y := endRadius F p₀ u' v' west r
      c*G r ≤ |y-x| ∧ x ≤ r + |y-x| := by
  obtain ⟨c,hc,he⟩ := h.2.2
  refine ⟨c,hc,?_⟩
  filter_upwards [he,hg] with r hh hg
  have hd := hh.2.2.2
  have hl := hh.2.2.1
  change c*G r < endRadius F p₀ u' v' rev r - startRadius F p₀ u' v' rev r at hd
  change startRadius F p₀ u' v' rev r < r at hl
  by_cases h' : west = rev
  · subst west
    exact ⟨hd.le.trans (le_abs_self _),hl.le.trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  have hx : startRadius F p₀ u' v' west = endRadius F p₀ u' v' rev := by
    cases rev <;> cases west <;> first | rfl | contradiction
  have hy : endRadius F p₀ u' v' west = startRadius F p₀ u' v' rev := by
    cases rev <;> cases west <;> first | rfl | contradiction
  dsimp only
  rw [hx,hy,abs_sub_comm]
  refine ⟨hd.le.trans (le_abs_self _),?_⟩
  linarith only [hl,le_abs_self (endRadius F p₀ u' v' rev r - startRadius F p₀ u' v' rev r)]

end SelectedArc

end Cut
end System
end STLC3
