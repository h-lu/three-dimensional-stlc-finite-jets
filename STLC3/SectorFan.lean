/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}


/-- Two independent cuts, each with its own family of normalized boxes. -/
structure Fan (F : Frame) (X : System m) where
  dir : Bool → Direction F X
  apart : det (dir false).W (dir true).W ≠ 0
  box : ∀ u a, Box (dir u) a

namespace Fan
variable (H : Fan F X) {j₀ : Bool} {M : Set (FastLabel F X)}

lemma exists_of (ho : F.Oriented X) (hX : X.drift 0 = 0) : Nonempty (Fan F X) := by
  obtain ⟨U,V,h⟩ := Direction.pair F X
  let D (b : Bool) := if b then V else U
  exact ⟨⟨D,h,fun b a => (Box.exists_of ho hX (D b) a).some⟩⟩

abbrev Tag (F : Frame) (X : System m) :=
  Bool ⊕ Bool × FastLabel F X × Option (FastLabel F X × Option Bool)

def test : Tag F X → Wall F
  | .inl false => boundary H.apart 1
  | .inl true => boundary H.apart (-1)
  | .inr (u,a,none) => (H.box u a).clock
  | .inr (u,a,some (b,none)) => (H.box u a).wall (H.box u b) 0 (by norm_num)
  | .inr (u,a,some (b,some false)) => (H.box u a).wall (H.box u b) 2 (by norm_num)
  | .inr (u,a,some (b,some true)) => (H.box u a).wall (H.box u b) (-2) (by norm_num)

def x (u : Bool) (a : FastLabel F X) := (H.box u a).D.Y.T
def y (u : Bool) (a : FastLabel F X) := (H.box u a).D.Y.A
def z (u : Bool) (a : FastLabel F X) := (H.box u a).D.Y.Z

def Good (S : Set State) :=
  ∀ t, ∀ q ∈ S, (H.test t).test q ≠ 0 ∧ ContinuousAt (H.test t).test q

variable {H}
namespace Good
variable (h : H.Good S)
include h

lemma separate (hq : q ∈ S) : |(H.dir false).line q| ≠ |(H.dir true).line q| := by
  rw [Ne,abs_eq_abs]
  have h₁ : (H.dir false).line q + (-1)*(H.dir true).line q ≠ 0 := (h (.inl true) q hq).1
  have h₂ : (H.dir false).line q + 1*(H.dir true).line q ≠ 0 := (h (.inl false) q hq).1
  rintro (he|he)
  · exact h₁ (by rw [he]; ring)
  exact h₂ (by rw [he]; ring)

lemma time (u : Bool) (a : FastLabel F X) (hq : q ∈ S) :
    H.x u a q ≠ 0 ∧ ContinuousAt (H.x u a) q := h (.inr (u,a,none)) q hq

lemma transverse (u : Bool) (a : FastLabel F X) (hq : q ∈ S) :
    H.y u a q ≠ 0 ∧ ContinuousAt (H.y u a) q := by
  have he : (H.test (.inr (u,a,some (a,none)))).test = H.y u a := by
    funext v
    change H.y u a v + 0*H.y u a v = H.y u a v
    ring
  rw [← he]
  exact h _ q hq

lemma compare (u : Bool) (a b : FastLabel F X) (hq : q ∈ S) :
    |H.y u a q| ≠ 2*|H.y u b q| := by
  have h₁ : H.y u a q + (-2)*H.y u b q ≠ 0 := (h (.inr (u,a,some (b,some true))) q hq).1
  have h₂ : H.y u a q + 2*H.y u b q ≠ 0 := (h (.inr (u,a,some (b,some false))) q hq).1
  rw [show 2*|H.y u b q| = |2*H.y u b q| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)],
    Ne,abs_eq_abs]
  rintro (he|he)
  · exact h₁ (by rw [he]; ring)
  exact h₂ (by rw [he]; ring)

end Good
end Fan
end FastSector
end STLC3
