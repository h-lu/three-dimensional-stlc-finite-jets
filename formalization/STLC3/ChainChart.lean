/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TapeReverse
public import STLC3.SampleSpeed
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


/-- The real a.e. chain on a given subinterval. Time is monotone,
and may identify two sides of a switch. Level zero here is Z₁.
The clock measures mass using aStar, so A = σ ∫ α. -/
structure Chart (B : Tape ι κ (Value U)) (d : ℕ) (u v : ι) where
  F : Sample Ω
  τ : ι → Ω → ℝ
  Z : κ → Ω → ℕ → ℝ → ℝ
  le : u ≤ v
  left : τ u = F.a
  right : τ v = F.b
  mono : MonotoneOn (fun x => along U (τ x)) (Icc u v)
  full : ∀ t, F.during U t → ∃ x ∈ Icc u v, along U (τ x) = along U t
  span : along U F.b - along U F.a ≲ₐ B.T
  coef : along U F.C ≲ₐ 1
  pay : along U F.e = B.ξ/B.σ
  mass : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y →
    along U (F.increment (τ x) (τ y))*B.σ = B.A x y
  load : ∀ x ∈ Icc u v, ∃ z ∈ Icc u x,
    along U (fun i => F.G i (τ x i)) ≲ₐ B.σ*B.size z+|B.P z|
  drives : ∀ j, F.Drives U (d+2) (Z j)
  next : ∀ j, F.Drives U (d+1) (fun i k => Z j i (k+1))
  base : ∀ j, ∀ x ∈ Icc u v, along U (Sample.trace (Z j) 0 (τ x)) = B.Z j x
  second : ∀ j, ∀ x ∈ Icc u v, along U (Sample.trace (Z j) 1 (τ x)) = B.Y j x

def Charts (B : Tape ι κ (Value U)) (d : ℕ) :=
  ∀ u v, u ≤ v → Nonempty (Chart B d u v)

namespace Chart
variable (F : Chart B d u v)
include F

lemma enters (hx : x ∈ Icc u v) : F.F.during U (F.τ x) := by
  unfold Sample.during
  rw [← F.left,← F.right]
  exact ⟨F.mono (left_mem_Icc.mpr F.le) hx hx.1,F.mono hx (right_mem_Icc.mpr F.le) hx.2⟩

lemma total : along U F.F.mass*B.σ = B.A u v := by
  have h := F.mass _ (left_mem_Icc.mpr F.le) _ (right_mem_Icc.mpr F.le) F.le
  rw [F.left,F.right] at h
  exact h

lemma load_bound (hs : ∀ t ∈ Icc u v, B.size t ≲ₐ H)
    (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.σ*H) :
    along U (fun i => F.F.G i (F.F.b i)) ≲ₐ B.σ*H := by
  obtain ⟨z,hz,hg⟩ := F.load v (right_mem_Icc.mpr F.le)
  rw [F.right] at hg
  exact hg.take ((hs z hz).mul_left _) (Dominated.abs_left.mpr (hp z hz))

lemma uniform (h : B.Regular) : F.F.Uniform U := by
  refine ⟨Dominated.cancel (z := B.σ) ?_ h.unit.ne',F.coef,F.span.faint h.short⟩
  rw [F.total,one_mul]
  exact (h.mass _ _ F.le).2.1

lemma traces {t : Ω → ℝ} (ht : F.F.during U t) (j : κ) :
    ∃ x ∈ Icc u v, along U (Sample.trace (F.Z j) 0 t) = B.Z j x ∧
      along U (Sample.trace (F.Z j) 1 t) = B.Y j x := by
  obtain ⟨x,hx,he⟩ := F.full t ht
  have hg (k : ℕ) : along U (Sample.trace (F.Z j) k t) =
      along U (Sample.trace (F.Z j) k (F.τ x)) :=
    along_eq.mpr ((along_eq.mp he).mono fun i hi => congrArg (F.Z j i k) hi.symm)
  exact ⟨x,hx,(hg 0).trans (F.base j _ hx),(hg 1).trans (F.second j _ hx)⟩

lemma transfer_side (h : Side (B.Y i) (fun _ => H) u v) :
    F.F.SignedAt U (F.Z i) H := by
  rcases h with h|h
  · left
    intro t ht
    obtain ⟨x,hx,_,he⟩ := F.traces ht i
    rw [he]
    exact h x hx
  right
  intro t ht
  obtain ⟨x,hx,_,he⟩ := F.traces ht i
  rw [he]
  exact h x hx

lemma expenses (h : B.Regular) (hs : ∀ t ∈ Icc u v, B.size t ≲ₐ H)
    (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.σ*H)
    (hm : B.A u v*H ≲ₐ M) (hc : B.ξ ≲ₐ M*B.σ) : along U F.F.cost ≲ₐ M := by
  apply (F.uniform h).expense
  · have hg := (F.load_bound hs hp).mul_left (along U F.F.mass)
    rw [← mul_assoc,F.total] at hg
    exact hg.trans hm
  rw [F.pay]
  exact (((F.uniform h).width.weak.bounded _).trans (hc.div h.unit.ne'))

end Chart
end Tape
end IntervalChain
end STLC3
