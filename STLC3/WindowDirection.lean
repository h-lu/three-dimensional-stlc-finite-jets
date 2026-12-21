/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GapControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

open Scale
variable {K L M H J : R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {r t : R}

namespace Tape
variable {B : Tape ι κ R}


variable {M₀ : ι → R}


/-- The first rescaled vector in (zd), with coordinates indexed by D. -/
def column (B : Tape ι κ R) (c : κ → R) (i : κ) (x : ι) := B.Z i x / c i

def component (B : Tape ι κ R) (c : κ → R) (M : ι → R) (x : ι) (i : κ) :=
  B.column c i x / M x

structure Magnitude (B : Tape ι κ R) (D : Set κ) (c : κ → R) (M : ι → R)
    (N : ℕ) : Prop where
  nn : ∀ x, 0 ≤ M x
  le : ∀ i ∈ D, ∀ x, |B.column c i x| ≤ M x
  reach : ∀ x, ∃ i ∈ D, M x ≤ (N:R)*|B.column c i x|
  diff : ∀ x y H, (∀ i ∈ D, B.column c i y-B.column c i x ≪ₐ H) → M y-M x ≪ₐ H

def Rises (M Q : ι → R) (x y : ι) :=
  ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, p ≤ q → M p ≤ 2*M q + Q q/100

def Falls (M Q : ι → R) (x y : ι) :=
  ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, p ≤ q → M q ≤ 2*M p + Q q/100

def Straight (B : Tape ι κ R) (D : Set κ) (c : κ → R)
    (M Q : ι → R) (δ : R) (x y : ι) :=
  (Rises M Q x y ∨ Falls M Q x y) ∧
  ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, 0 < M p → 0 < M q →
    Q p ≤ 10*M p → Q q ≤ 10*M q → ∀ i ∈ D,
    |B.component c M p i - B.component c M q i| ≤ δ

def tolerance (R : Type) [_root_.Field R] (N : ℕ) : R :=
  1/(32*((N:R)+1)^2)

/-- Direction and size estimate for the vector chain starting at level one. -/
def VectorEstimate [Fintype κ] (B : Tape ι κ R) (n : ℕ) :=
  ∀ a b D c Q, B.Window a b D c Q →
    ∃ M : ι → R, B.Magnitude D c M (Fintype.card κ) ∧
      Hits (Icc a b) n (B.Straight D c M Q (tolerance R (Fintype.card κ)))

/-- Integrated first-level variation on a small-mass subinterval.
C is the reference speed for this coordinate. -/
def VariationEstimate (B : Tape ι κ R) :=
  ∀ (j : κ) (x y u v : ι) (C H : R), x ≤ u → u ≤ v → v ≤ y →
    0 < C → 0 < H → B.A x y ≪ₐ C → B.A u v ≪ₐ B.A x y →
    B.ξ ≪ₐ B.σ*C*H →
    (∀ t ∈ Icc x y, B.size t ≲ₐ H) →
    (∀ t ∈ Icc x y, B.P t ≲ₐ B.σ*H) →
    (∀ t ∈ Icc x y, B.Z j t ≲ₐ C*H) →
    B.Z j v - B.Z j u ≪ₐ C*H

namespace Window
variable (W : B.Window a b D c Q₀)
    (G : B.Magnitude D c M₀ n)
include W G

lemma echo (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hu' : B.l u ∈ D) (hv' : B.l v ∈ D)
    (hm : B.Modest D Q₀ u v) (hx : x ∈ Icc u v) :
    ∃ z ∈ Icc u v, B.size x ≤ M₀ z + Q₀ v / 100 := by
  obtain ⟨z,hz,hd,he⟩ := W.signal hu hv hu' hv' hm hx
  exact ⟨z,hz,he.trans (add_le_add_left (G.le _ hd _) _)⟩

lemma record (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hm : B.Modest D Q₀ u v)
    (hh : B.Retained D Q₀ u v) :
    ∃ z ∈ Icc u v, Q₀ v ≤ 2*M₀ z := by
  obtain ⟨x,hx,he⟩ := hh.2.1
  obtain ⟨z,hz,h⟩ := W.echo G hu hv (hh.1.1.symm ▸ W.main)
    (hh.1.2.1.symm ▸ W.main) hm hx
  exact ⟨z,hz,by linarith [G.nn z]⟩

lemma lower_rise (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hm : B.Modest D Q₀ u v) (hr : Rises M₀ Q₀ u v) (hp : p ∈ Icc u v)
    (hh : B.Retained D Q₀ u p) (hx : x ∈ Icc p v) (hd : B.l x ∈ D) :
    Q₀ x ≤ 10*M₀ x := by
  have hi := Icc_subset_Icc hu.1 hv.2
  have hx' := Icc_subset_Icc hp.1 (le_refl v) hx
  have he := hi hx'
  have hs : Q₀ p ≤ 4*M₀ x + Q₀ x/50 := by
    obtain ⟨z,hz,hg⟩ := W.record G hu (hi hp) (hm.subset le_rfl hp.2) hh
    linarith [hr z ⟨hz.1,hz.2.trans hp.2⟩ x hx' (hz.2.trans hx.1)]
  have ht : Q₀ x ≤ 4*M₀ x + Q₀ x/50 := by
    refine W.extend _ (hi hp) _ he hx.1 _ hs ?_
    intro t ht
    obtain ⟨z,hz,hg⟩ := W.echo G (hi hp) he (hh.1.2.1.symm ▸ W.main) hd
      (hm.subset hp.1 hx.2) ht
    linarith [hr z (Icc_subset_Icc hp.1 hx.2 hz) x hx' hz.2,G.nn x]
  linarith [G.nn x]

lemma lower_fall (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hm : B.Modest D Q₀ u v) (hr : Falls M₀ Q₀ u v) (hp : p ∈ Icc u v)
    (hh : B.Retained D Q₀ p v) (hx : x ∈ Icc u p) :
    Q₀ v ≤ 5*M₀ x := by
  have hi := Icc_subset_Icc hu.1 hv.2
  have hx' := Icc_subset_Icc (le_refl u) hp.2 hx
  obtain ⟨z,hz,hg⟩ := W.record G (hi hp) hv (hm.subset hp.1 le_rfl) hh
  have hz' := Icc_subset_Icc hp.1 (le_refl v) hz
  linarith [hr x hx' z hz' (hx.2.trans hz.1),G.nn x,W.inc (hi hz') hv hz.2]

end Window
end Tape
end IntervalChain
end STLC3
