/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraBounds
public import STLC3.DrivenSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale
variable {Ω : Type} {U : Ultrafilter Ω} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Ω → ℕ → ℝ → E} {Z : Ω → ℕ → ℝ → ℝ}
  {x y z C : Ω → ℝ} {M N H K : Value U} {d n : ℕ}


/-- A real family of intervals. No uniform lower bound on their length
or on the integral of the shift is required. -/
structure Sample (Ω : Type) where
  a : Ω → ℝ
  b : Ω → ℝ
  α : Ω → ℝ → ℝ
  G : Ω → ℝ → ℝ
  C : Ω → ℝ
  e : Ω → ℝ

namespace Sample
variable {F : Sample Ω}

def mass (F : Sample Ω) (i : Ω) := ∫ t in F.a i..F.b i, F.α i t
def cost (F : Sample Ω) (i : Ω) :=
  penalty (F.C i) (F.e i) (F.a i) (F.b i) (F.mass i) (F.G i (F.b i))

def trace (Y : Ω → ℕ → ℝ → ℝ) (j : ℕ) (x : Ω → ℝ) : Ω → ℝ := fun i => Y i j (x i)

def during (F : Sample Ω) (U : Ultrafilter Ω) (x : Ω → ℝ) :=
  along U x ∈ Icc (along U F.a) (along U F.b)

structure Uniform (F : Sample Ω) (U : Ultrafilter Ω) : Prop where
  total : along U F.mass ≲ₐ 1
  const : along U F.C ≲ₐ 1
  width : along U F.b-along U F.a ≪ₐ 1

def Drives (F : Sample Ω) (U : Ultrafilter Ω) (d : ℕ) (Y : Ω → ℕ → ℝ → E) :=
  ∀ᶠ i in U, Driven (Y i) d (F.α i) (F.G i) (F.C i) (F.e i) (F.a i) (F.b i)

lemma Uniform.epsilon (h : F.Uniform U) :
    along U (fun i => F.C i * (F.b i-F.a i)) ≪ₐ 1 := by
  rw [along_mul,along_sub]
  simpa only [one_mul] using h.const.mul_faint h.width

lemma Uniform.speed (h : F.Uniform U) (hd : 1 < d) (hz : F.Drives U d Z) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ᶠ i in U, SpeedBounds (Z i) (F.α i) (F.a i) (F.b i) (F.mass i)
      k (F.C i*(F.b i-F.a i)) (F.cost i) := by
  obtain ⟨D,hD,hh⟩ := at_most h.total
  obtain ⟨k,δ,hk,hδ,he⟩ := speed_bounds hd hD
  refine ⟨k,hk,?_⟩
  filter_upwards [hz,hh,eventually_small h.epsilon hδ] with i hi hl hr
  exact he hi rfl hl ((le_abs_self _).trans hr.le)

lemma Uniform.expense (h : F.Uniform U)
    (h₁ : along U F.mass * along U (fun i => F.G i (F.b i)) ≲ₐ H)
    (h₂ : (along U F.b-along U F.a)*along U F.e ≲ₐ H) : along U F.cost ≲ₐ H :=
  (h.const.bounded _).trans (h₁.add h₂)

lemma Drives.le (h : F.Drives U d Y) : along U F.a ≤ along U F.b :=
  along_le.mpr (h.mono fun _ g => g.le)

lemma Drives.base (h : F.Drives U d Y) : 0 ≤ along U F.mass :=
  along_nn.mpr (h.mono fun _ g => g.mass)

lemma Drives.cont (h : F.Drives U d Z) (hn : n < d) :
    ∀ᶠ i in U, F.a i ≤ F.b i ∧ ContinuousOn (Z i n) (Icc (F.a i) (F.b i)) := by
  filter_upwards [h] with i hi
  exact ⟨hi.le,by simpa only [uIcc_of_le hi.le] using (hi.regular n hn).continuousOn⟩

def SignedAt (F : Sample Ω) (U : Ultrafilter Ω) (Z : Ω → ℕ → ℝ → ℝ) (H : Value U) :=
  (∀ x, F.during U x → max (along U (trace Z 1 x)) 0 ≲ₐ H) ∨
  (∀ x, F.during U x → max (-along U (trace Z 1 x)) 0 ≲ₐ H)

lemma Drives.signed_bound (h : F.Drives U d Z) (hd : 1 < d) (hs : F.SignedAt U Z H) :
    ∃ L : Ω → ℝ, along U L ≲ₐ H ∧ ∀ᶠ i in U, 0 ≤ L i ∧
      ((∀ t ∈ Icc (F.a i) (F.b i), Z i 1 t ≤ L i) ∨
       (∀ t ∈ Icc (F.a i) (F.b i), -L i ≤ Z i 1 t)) := by
  rcases hs with hs|hs
  · obtain ⟨L,hL,h₁⟩ := interval_max (U := U)
      (f := fun i t => max (Z i 1 t) 0)
      ((h.cont hd).mono fun _ h => ⟨h.1,h.2.sup (continuousOn_const (c := 0))⟩)
      (K := H) (fun x hx => by rw [along_max,along_zero]; exact hs x hx)
    refine ⟨L,hL,?_⟩
    filter_upwards [h₁,h] with i hi hg
    exact ⟨(le_max_right _ _).trans (hi _ (left_mem_Icc.mpr hg.le)),
      Or.inl fun t ht => (le_max_left _ _).trans (hi t ht)⟩
  obtain ⟨L,hL,h₁⟩ := interval_max (U := U)
    (f := fun i t => max (-Z i 1 t) 0)
    ((h.cont hd).mono fun _ h => ⟨h.1,h.2.neg.sup (continuousOn_const (c := 0))⟩)
    (K := H) (fun x hx => by rw [along_max,along_zero,along_neg]; exact hs x hx)
  refine ⟨L,hL,?_⟩
  filter_upwards [h₁,h] with i hi hg
  exact ⟨(le_max_right _ _).trans (hi _ (left_mem_Icc.mpr hg.le)),
    Or.inr fun t ht => neg_le.mp ((le_max_left _ _).trans (hi t ht))⟩

end Sample
end IntervalChain
end STLC3
