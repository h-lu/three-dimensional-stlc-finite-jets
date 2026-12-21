/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrackSide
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


def Winds (F : Frame) (a : ℝ) (rev west : Bool) (N : ℕ) (p : ℝ → State) (r : ℝ) :=
  ∃ u v, Boundaries N u v ∧ Excursion F a p u v ∧ Leaves F a p u v west ∧
    Arrives F a p u v (!west) ∧ Y F (p (headAt rev u v)) < r ∧ Y F (p (tailAt rev u v)) = r

/-- Follow the inward path, then the outward path. At the join
we require equality only of the two planar projections. -/
def Connects (F : Frame) (a : ℝ) (M N : ℕ) (q p : ℝ → State) (r : ℝ) :=
  ∃ x s t y : ℝ, Boundaries M x s ∧ Boundaries N t y ∧
    Visit F a (q x) ∧ Y F (q x) = r ∧ Visit F a (p y) ∧ Y F (p y) = r ∧
    F.P (q s) = F.P (p t) ∧
    ((∃ w ∈ Icc x s, T F a (q w) = 0 ∧ Y F (q w) < 0) ∨
      ∃ w ∈ Icc t y, T F a (p w) = 0 ∧ Y F (p w) < 0)

lemma Winds.connects (h : Winds F a false west N p' r) (h' : Winds F a true west M q' r) :
    Connects F a M N q' p' r := by
  obtain ⟨u,v,hb,he,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨x,y,hb',he',h₁',h₂',h₃',h₄'⟩ := h'
  obtain ⟨t,ht,s,hs,hh,ho⟩ := he.cross he' h₁ h₂ h₁' h₂'
    (lt_of_lt_of_eq h₃ (Eq.symm h₄')) (lt_of_lt_of_eq h₃' (Eq.symm h₄))
  exact ⟨x,s,t,v,⟨hb'.1,hs.1,hs.2.trans hb'.2.2⟩,⟨hb.1.trans ht.1,ht.2,hb.2.2⟩,
    he'.start,h₄',he.finish,h₄,hh.symm,ho⟩


namespace Track
variable (h : Track X F a rev N D p₀ τ ξ G)
include h

lemma normalized (ha : AtVisits X F a P t k n N p₀ ξ)
    (hs : NoSweep X F a P t (D+2+1) k n) :
    ∃ west, Departure X F a P t k n false west ∧ Departure X F a P t k n true (!west) ∧
      ∃ σ, Zoom σ ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), Winds F a rev west N (p₀ (σ y)) y := by
  obtain ⟨u,v,hu⟩ := h.window
  obtain ⟨west,h₁,h₂,h₃⟩ := h.winding ha hs hu
  obtain ⟨c,hc,he⟩ := hu.2.2
  have hv : AtVisit F a N p₀ (fun r => tailAt rev (u r) (v r)) :=
    he.mono fun _ e => ⟨e.1.tail rev,e.2.1.tail rev⟩
  have ht := hv.zoom h.known h.small (known_tail rev hu.1 hu.2.1)
  obtain ⟨σ,hσ,hh⟩ := ht.right_inverse
  refine ⟨west,h₁,h₂,σ,hσ,?_⟩
  filter_upwards [hh,hσ.tends.eventually he,hσ.tends.eventually h.pos,hσ.tends.eventually h₃]
    with y hh he hp hw
  refine ⟨_,_,he.1,he.2.1,hw.1,hw.2,?_,hh⟩
  exact lt_of_lt_of_eq (sub_pos.mp ((mul_pos hc hp).trans he.2.2.2)) hh

end Track

theorem connects (hp : Track X F a false N D p₀ τ ξ G)
    (hq : Track X F a true M D q₀ σ ω G')
    (ha : AtVisits X F a P t k n N p₀ ξ) (hb : AtVisits X F a P t k n M q₀ ω)
    (hs : NoSweep X F a P t (D+2+1) k n) :
    ∃ f g, Zoom f ∧ Zoom g ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), Connects F a M N (q₀ (g y)) (p₀ (f y)) y := by
  obtain ⟨w,hw,_,f,hf,hp⟩ := hp.normalized ha hs
  obtain ⟨v,_,hv,g,hg,hq⟩ := hq.normalized hb hs
  have hn : (!v) ≠ w := fun h => hw.not_arrival (by omega) hs (h ▸ hv)
  have hh : v = w := by cases v <;> cases w <;> first | rfl | exact (hn rfl).elim
  subst v
  exact ⟨f,g,hf,hg,(hp.and hq).mono fun _ h => h.1.connects h.2⟩

end Cut
end System
end STLC3
