/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChartCount
public import STLC3.RawReflect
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
variable {Ω : Type} {U : Ultrafilter Ω} {ι : Type} [LinearOrder ι] {κ : Type}
  {u v w x y z p q : ι} {M H K A : Value U} {d n : ℕ} {i : κ}
  {Q : ι → Value U} {D : Set κ} {c : κ → Value U}
namespace Tape
variable {B : Tape ι κ (Value U)}


/-- One realization of the scalar chains before passage to a running
majorant. The forcing g can be set to zero at the switches, where
only the a.e. differential inequalities are used. -/
structure Ribbon (B : Tape ι κ (Value U)) (d : ℕ) where
  τ : ι → Ω → ℝ
  α : Ω → ℝ → ℝ
  g : Ω → ℝ → ℝ
  C : Ω → ℝ
  e : Ω → ℝ
  Z : κ → Ω → ℕ → ℝ → ℝ
  mono : Monotone (fun t => along U (τ t))
  full : ∀ x y, x ≤ y → ∀ t, along U t ∈ Icc (along U (τ x)) (along U (τ y)) →
    ∃ z ∈ Icc x y, along U (τ z) = along U t
  span : ∀ x y, x ≤ y → along U (τ y) - along U (τ x) ≲ₐ B.T
  coef : along U C ≲ₐ 1
  pay : along U e = B.ξ/B.σ
  mass : ∀ x y, x ≤ y →
    along U (fun i => ∫ t in τ x i..τ y i, α i t)*B.σ = B.A x y
  load : ∀ z, along U (fun i => g i (τ z i)) ≲ₐ B.σ*B.size z+|B.P z|
  first : ∀ j x y, x ≤ y → ∀ᶠ i in U,
    Raw (Z j i) (d+2) (α i) (g i) (C i) (e i) (τ x i) (τ y i)
  next : ∀ j x y, x ≤ y → ∀ᶠ i in U,
    Raw (fun k => Z j i (k+1)) (d+1) (α i) (g i) (C i) (e i) (τ x i) (τ y i)
  base : ∀ j x, along U (Sample.trace (Z j) 0 (τ x)) = B.Z j x
  second : ∀ j x, along U (Sample.trace (Z j) 1 (τ x)) = B.Y j x

namespace Ribbon
variable (R : Ribbon B d)
include R

lemma history_bound (hux : u ≤ x) : ∃ z ∈ Icc u x,
    along U (fun i => history (R.τ u i) (R.g i) (R.τ x i)) ≲ₐ
      B.σ*B.size z + |B.P z| := by
  have hg : ∀ᶠ i in U, ∃ t ∈ Icc (R.τ u i) (R.τ x i),
      history (R.τ u i) (R.g i) (R.τ x i) ≤ 2*|R.g i t| := by
    filter_upwards [along_le.mp (R.mono hux)] with i hi
    exact history_select hi
  obtain ⟨t,ht⟩ := select_eventually hg
  obtain ⟨z,hz,he⟩ := R.full u x hux t (along_icc.mpr (ht.mono fun _ h => h.1))
  refine ⟨z,hz,?_⟩
  have hk : |along U (fun i => history (R.τ u i) (R.g i) (R.τ x i))| ≤
      2*|along U (fun i => R.g i (R.τ z i))| := by
    rw [← along_abs,← along_abs,← along_num U 2,← along_mul,along_le]
    filter_upwards [ht,along_eq.mp he,R.first B.E u x hux] with i hi hi' hR
    have h₀ := (abs_nonneg _).trans (history_large hR.bound hi.1 le_rfl)
    rw [abs_of_nonneg h₀,hi']
    exact hi.2
  exact (via hk).trans (((finite_scalar 2).bounded _).trans (Dominated.abs_left.mpr (R.load _)))

def sample (R : Ribbon B d) (u v : ι) : Sample Ω where
  a := R.τ u
  b := R.τ v
  α := R.α
  G i := history (R.τ u i) (R.g i)
  C := R.C
  e := R.e

theorem charts : B.Charts d := by
  intro a b hab
  exact ⟨⟨R.sample a b,R.τ,R.Z,hab,rfl,rfl,R.mono.monotoneOn _,R.full a b hab,
    R.span a b hab,R.coef,R.pay,fun _ _ _ _ he => R.mass _ _ he,
    fun _ hx => R.history_bound hx.1,fun j => (R.first j a b hab).mono fun _ hi => hi.driven,
    fun j => (R.next j a b hab).mono fun _ hi => hi.driven,
    fun j x _ => R.base j x,fun j x _ => R.second j x⟩⟩

end Ribbon
end Tape
end IntervalChain
end STLC3
