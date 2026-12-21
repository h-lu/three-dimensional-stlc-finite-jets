/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainRibbon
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

namespace Ribbon

open OrderDual

def reverse (R : Ribbon B d) : Ribbon B.reverse d where
  τ x i := -R.τ (ofDual x) i
  α i t := R.α i (-t)
  g i t := R.g i (-t)
  C := R.C
  e := R.e
  Z j i := reflected 1 (R.Z j i)
  mono := by
    intro x y he
    simp only [along_neg]
    exact neg_le_neg (R.mono (show ofDual y ≤ ofDual x from he))
  full := by
    intro x y he t ht
    simp only [along_neg,mem_Icc] at ht
    obtain ⟨z,hz,hg⟩ := R.full (ofDual y) (ofDual x) he (fun i => -t i)
      ⟨le_neg.mpr ht.2,neg_le.mpr ht.1⟩
    exact ⟨toDual z,⟨hz.2,hz.1⟩,by rw [along_neg,ofDual_toDual,hg,along_neg,neg_neg]⟩
  span := by
    intro x y h
    rw [along_neg,along_neg,neg_sub_neg]
    exact R.span (ofDual y) (ofDual x) h
  coef := R.coef
  pay := R.pay
  mass := by
    intro x y h
    simp only [intervalIntegral.integral_comp_neg,neg_neg]
    exact R.mass (ofDual y) (ofDual x) h
  load := by
    intro z
    rw [reverse_size]
    simp only [neg_neg]
    exact R.load (ofDual z)
  first := by
    intro j x y h
    filter_upwards [R.first j (ofDual y) (ofDual x) h] with i hi
    exact hi.reflect 1
  next := by
    intro j x y h
    filter_upwards [R.next j (ofDual y) (ofDual x) h] with i hi
    exact hi.reflect 2
  base := by
    intro j x
    change along U (fun i => reflected 1 (R.Z j i) 0 (-R.τ (ofDual x) i)) =
      -B.Z j (ofDual x)
    simp only [reflected,zero_add,pow_one,neg_one_mul,neg_neg,along_neg]
    exact congrArg Neg.neg (R.base j (ofDual x))
  second := by
    intro j x
    change along U (fun i => reflected 1 (R.Z j i) 1 (-R.τ (ofDual x) i)) = B.Y j (ofDual x)
    simp only [reflected,show 1+1 = (2:ℕ) by rfl,sq,neg_mul_neg,one_mul,neg_neg]
    exact R.second j (ofDual x)

end Ribbon

/-- Ordered-interval bound from the low-level estimates and one
a.e. realization of both starting levels of the high-order chain. -/
theorem ribbon_count (k d : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ {Ω : Type} {U : Ultrafilter Ω} {ι : Type} [LinearOrder ι] {κ : Type} [Fintype κ]
      (B : Tape ι κ (Value U)), Fintype.card κ = k → B.Regular →
      Ribbon B d → ¬ Blocks univ N B.block := by
  obtain ⟨N,hN,he⟩ := chart_count k d
  exact ⟨N,hN,fun B hk hr R => he B hk hr R.charts R.reverse.charts⟩

end Tape
end IntervalChain
end STLC3
