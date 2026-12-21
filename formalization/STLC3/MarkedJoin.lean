/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LongLeg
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


lemma Boundaries.sub (h : Boundaries N x y) (hu : x ≤ u) (hv : v ≤ y) (huv : u ≤ v) :
    Boundaries N u v := ⟨h.1.trans hu,huv,hv.trans h.2.2⟩

lemma Boundaries.left (h : Boundaries N x y) (hu : u ∈ Icc x y) : Boundaries N x u :=
  h.sub le_rfl hu.2 hu.1

lemma Boundaries.right (h : Boundaries N x y) (hu : u ∈ Icc x y) : Boundaries N u y :=
  h.sub hu.1 le_rfl hu.2

structure Plays (B : Pack E) (t δ ε : ℝ) (N : ℕ) (p : ℝ → State) : Prop where
  stable : B.Stable t δ
  nonneg : 0 ≤ ε
  size : ε+ε ≤ δ/2
  small : ∀ s ∈ Icc (0:ℝ) N, ‖p s‖ ≤ δ/2
  pass : ∀ u v, Boundaries N u v → B.Pass t (p u) (p v) ε

namespace Plays
variable (h : Plays B t δ ε N p')
include h

lemma start (hb : Boundaries N x y) : ‖p' x‖ ≤ δ/2 := h.small _ (hb.head false)

lemma finish (hb : Boundaries N x y) : ‖p' y‖ ≤ δ/2 := h.small _ (hb.head true)

lemma joined (h' : Plays B t δ ε M q') (hu : Boundaries N x y)
    (hv : Boundaries M u v) (he : ‖p' y - q' u‖ ≤ ε) :
    (B.seq B).Pass t (p' x) (q' v) (5*ε) := by
  exact (((h.pass _ _ hu).target he).seq (h'.pass _ _ hv) h.stable (h'.start hv)
    h.size).enlarge (by linarith)

lemma single (hu : Boundaries N x y) : (B.seq B).Pass t (p' x) (p' y) (5*ε) :=
  h.joined h hu (hu.right (right_mem_Icc.mpr hu.2.1))
    (by rw [sub_self,norm_zero]; exact h.nonneg)

end Plays

def OppositePoint (F : Frame) (a δ : ℝ) (z : State) :=
  ‖z‖ ≤ δ/2 ∧ T F a z = 0 ∧ Y F z < 0

def MarkedJoin (X : System m) (F : Frame) (a : ℝ) (B : Pack E)
    (t δ ε r : ℝ) (x y : State) :=
  ∃ i, X.speed (T F a) i ≠ 0 ∧ ∃ d ∈ Icc (r^2) t, ∃ p q z : State,
    ‖p‖ ≤ δ/2 ∧ ‖q‖ ≤ δ/2 ∧ OppositePoint F a δ z ∧
    B.Pass t x p ε ∧ leg X i (p,d) = q ∧ B.Pass t q z ε ∧ B.Pass t z y ε

lemma MarkedJoin.first (hp : Plays B t δ ε N p') (hq : Plays B t δ ε M q')
    (hu : Boundaries N u v) (hv : Boundaries M x y) (hc : ‖p' v - q' x‖ ≤ ε)
    (hw : w₁ ∈ Icc u v) (hz : T F a (p' w₁) = 0) (hy : Y F (p' w₁) < 0)
    (hm : LongLeg X (T F a) t r p' u w₁) :
    MarkedJoin X F a (B.seq B) t δ (5*ε) r (p' u) (q' y) := by
  obtain ⟨s,hs,w,hw',i,hi,d,hd,he⟩ := hm
  have hu' := hu.left hw
  have hs' := hu'.left hs
  have hb := (hu'.right hs).right hw'
  exact ⟨i,hi,d,hd,_,_,_,hp.finish hs',hp.start hb,⟨hp.finish hu',hz,hy⟩,
    hp.single hs',he,hp.single hb,hp.joined hq (hu.right hw) hv hc⟩

lemma MarkedJoin.middle (hp : Plays B t δ ε N p') (hq : Plays B t δ ε M q')
    (hu : Boundaries N u v) (hv : Boundaries M x y) (hc : ‖p' v - q' x‖ ≤ ε)
    (hw : w₁ ∈ Icc x y) (hz : T F a (q' w₁) = 0) (hy : Y F (q' w₁) < 0)
    (hm : LongLeg X (T F a) t r p' u v) :
    MarkedJoin X F a (B.seq B) t δ (5*ε) r (p' u) (q' y) := by
  obtain ⟨s,hs,w,hw',i,hi,d,hd,he⟩ := hm
  have hs' := hu.left hs
  have hb := (hu.right hs).right hw'
  exact ⟨i,hi,d,hd,_,_,_,hp.finish hs',hp.start hb,⟨hq.finish (hv.left hw),hz,hy⟩,
    hp.single hs',he,hp.joined hq hb (hv.left hw) hc,hq.single (hv.right hw)⟩

lemma MarkedJoin.last (hp : Plays B t δ ε N p') (hq : Plays B t δ ε M q')
    (hu : Boundaries N u v) (hv : Boundaries M x y) (hc : ‖p' v - q' x‖ ≤ ε)
    (hw : w₁ ∈ Icc x y) (hz : T F a (q' w₁) = 0) (hy : Y F (q' w₁) < 0)
    (hm : LongLeg X (T F a) t r q' x w₁) :
    MarkedJoin X F a (B.seq B) t δ (5*ε) r (p' u) (q' y) := by
  obtain ⟨s,hs,w,hw',i,hi,d,hd,he⟩ := hm
  have hv' := hv.left hw
  have hs' := hv'.left hs
  have hb := (hv'.right hs).right hw'
  exact ⟨i,hi,d,hd,_,_,_,hq.finish hs',hq.start hb,⟨hq.finish hv',hz,hy⟩,
    hp.joined hq hu hs' hc,he,hq.single hb,hq.single (hv.right hw)⟩

end Cut
end System
end STLC3
