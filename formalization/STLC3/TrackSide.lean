/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitRadius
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



namespace Track
variable (h : Track X F a rev N D p₀ τ ξ G)
include h

lemma side (ha : AtVisits X F a P t k n N p₀ ξ)
    (hs : NoSweep X F a P t (D+2+1) k n) (hu : SelectedArc F a rev N p₀ G u' v')
    (b : Bool) : ∃ west, Departure X F a P t k n b west ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), Side b F a (p₀ r) (u' r) (v' r) west := by
  let f := startRadius F p₀ u' v' b
  let g := endRadius F p₀ u' v' b
  have hv := hu.visits b
  have hf : Zoom f := hv.zoom h.known h.small (known_head b hu.1 hu.2.1)
  obtain ⟨σ,hσ,he⟩ := hf.right_inverse
  let H := fun y => |g (σ y) - y|
  have hg : RescaleGap D σ G H := by
    refine ⟨hσ,h.span.mono fun _ hh => hh.1,?_⟩
    obtain ⟨c,hc,hh⟩ := hu.change h.pos b
    refine ⟨c,hc,?_⟩
    filter_upwards [hσ.tends.eventually hh,he] with y hy he
    change c*G (σ y) ≤ |g (σ y)-f (σ y)| ∧ f (σ y) ≤ σ y+|g (σ y)-f (σ y)| at hy
    rw [he] at hy
    exact hy
  have hb : ∀ᶠ y in 𝓝[>] (0:ℝ), ξ (σ y) ≤ y^2 ∧
      ∀ w ∈ Icc (0:ℝ) N, Seen X P t k n y (p₀ (σ y) w) := by
    filter_upwards [hσ.tends.eventually hv,hσ.tends.eventually ha.seen,he]
      with y hv ha he
    have hh := ha _ hv.1 hv.2
    change ξ (σ y) ≤ f (σ y)^2 ∧
      ∀ w ∈ Icc (0:ℝ) N, Seen X P t k n (f (σ y)) (p₀ (σ y) w) at hh
    rwa [he] at hh
  have hp : Panel X (T F a) P t k n N (fun y => p₀ (σ y)) (fun y => τ (σ y))
      (fun y => ξ (σ y)) H :=
    ⟨h.known.reparam hσ,h.small.reparam hσ,h.parts.reparam hσ,
      hg.pace h.pace (hb.mono fun _ h => h.1),hb.mono fun _ h => h.2⟩
  have ht := (ha.angle _ hv).reparam hσ he
  obtain ⟨c,_,hc⟩ := hu.2.2
  obtain ⟨west,hd,hw⟩ := hp.depart hs (hσ.pull hu.1) (hσ.pull hu.2.1)
    (by
      filter_upwards [he,hσ.tends.eventually hc,hg.power] with y he hc hh
      exact ⟨hc.1,hc.2.1,he,rfl,hh⟩) ht
  exact ⟨west,hd,hσ.covers (P := fun r => Side b F a (p₀ r) (u' r) (v' r) west) hw⟩

lemma winding (ha : AtVisits X F a P t k n N p₀ ξ)
    (hs : NoSweep X F a P t (D+2+1) k n) (hu : SelectedArc F a rev N p₀ G u' v') :
    ∃ west, Departure X F a P t k n false west ∧ Departure X F a P t k n true (!west) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), Leaves F a (p₀ r) (u' r) (v' r) west ∧
        Arrives F a (p₀ r) (u' r) (v' r) (!west) := by
  obtain ⟨w,hw,hw'⟩ := h.side ha hs hu false
  obtain ⟨b,hb,hb'⟩ := h.side ha hs hu true
  have hn : b ≠ w := fun he => hw.not_arrival (by omega) hs (he ▸ hb)
  have he : b = !w := by cases b <;> cases w <;> first | rfl | contradiction
  subst b
  exact ⟨w,hw,hb,hw'.and hb'⟩

end Track

end Cut
end System
end STLC3
