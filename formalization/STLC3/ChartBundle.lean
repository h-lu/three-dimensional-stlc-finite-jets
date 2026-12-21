/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChartNorm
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

variable [Fintype D]
namespace Chart
variable (F : Chart B d u v)


def matrix (F : Chart B d u v) (D : Set κ) (c : κ → Value U) (i : Ω) :=
  bundle (fun j : D => F.Z j i) (fun j => Scale.repr (c j) i)

def rescale (F : Chart B d u v) (D : Set κ) [Fintype D] (K : Value U) : Sample Ω where
  a := F.F.a
  b := F.F.b
  α := F.F.α
  G i t := F.F.G i t / Scale.repr K i
  C i := Fintype.card D*F.F.C i
  e i := F.F.e i/Scale.repr K i

def factor (B : Tape ι κ (Value U)) (K : Value U) :=
  fun i => Scale.repr B.σ i/Scale.repr K i

include F

lemma matrix_entries (hx : x ∈ Icc u v) :
    ∀ᶠ i in U, F.matrix D c i 0 (F.τ x i) = B.entries D c x i := by
  have he : ∀ᶠ i in U, ∀ j : D, F.Z j i 0 (F.τ x i) / Scale.repr (c j) i =
      Scale.repr (B.column c j x) i := by
    refine eventually_all.mpr fun j => along_eq.mp ?_
    rw [along_div,along_repr,along_repr,column]
    exact congrArg (fun z => z/c j) (F.base j x hx)
  filter_upwards [he] with i hi
  ext j
  exact hi j

lemma matrix_norm (hx : x ∈ Icc u v) :
    along U (fun i => ‖F.matrix D c i 0 (F.τ x i)‖) = B.length D c x :=
  along_eq.mpr ((F.matrix_entries (D := D) (c := c) hx).mono fun _ hi => congrArg norm hi)

lemma matrix_unit (hx : x ∈ Icc u v) (j : D) :
    along U (fun i => unit (F.matrix D c i 0 (F.τ x i)) j) =
      B.component c (B.length D c) x j := by
  rw [← B.unit_entry c x j,along_eq]
  filter_upwards [F.matrix_entries (D := D) (c := c) hx] with i hi
  rw [hi]

lemma rescale_uniform (h : B.Regular) (D : Set κ) [Fintype D] (K : Value U) :
    (F.rescale D K).Uniform U := by
  refine ⟨(F.uniform h).total,?_,(F.uniform h).width⟩
  change along U (fun i => Fintype.card D*F.F.C i) ≲ₐ _
  rw [along_mul,along_nat]
  exact (finite_scalar _).mul_bound F.coef

lemma rescale_driven [Nonempty D] (hk : 0 < K) (hm : ∀ j ∈ D, K ≤ c j) :
    (F.rescale D K).Drives U (d+2) (F.matrix D c) := by
  have he : ∀ᶠ i in U, ∀ j : D, Driven (F.Z j i) (d+2) (F.F.α i)
      (F.F.G i) (F.F.C i) (F.F.e i) (F.F.a i) (F.F.b i) :=
    eventually_all.mpr (fun j => F.drives j)
  have ht : ∀ᶠ i in U, ∀ j : D, Scale.repr K i ≤ Scale.repr (c j) i :=
    eventually_all.mpr fun j => along_le.mp (by rw [along_repr,along_repr]; exact hm _ j.property)
  have hg : ∀ᶠ i in U, 0 < Scale.repr K i := along_pos.mp (by rwa [along_repr])
  filter_upwards [he,ht,hg] with i hi hw hl
  exact driven_bundle (Y := fun j : D => F.Z j i) (c := fun j => Scale.repr (c j) i) hi hl hw

lemma rescale_cost (W : B.Window u v D c Q) (j : κ) (hj : j ∈ D)
    (hx : x ∈ Icc u v) :
    along U (fun i => (F.rescale D (c j)).threshold (factor B (c j)) i (F.τ x i)) ≲ₐ Q x := by
  have hh := F.local_cost W.inc W.front (fun _ h => W.price h) hx
  have ht := (W.mixed hj hx).weak
  rw [mul_comm B.σ,mul_right_comm,mul_comm (c j) (Q x)] at ht
  simp only [Sample.threshold,rescale,factor,along_add,along_div,along_repr,F.pay]
  apply Dominated.add
  · rw [div_div_div_cancel_right₀ (W.pos j).ne']
    rw [mul_comm] at hh
    exact hh.div W.reg.unit.ne'
  exact (ht.div W.reg.unit.ne').div (W.pos j).ne'

lemma rescale_light (D : Set κ) [Fintype D] (ha : B.A u v ≪ₐ K) :
    along U ((F.rescale D K).mass) * along U (factor B K) ≪ₐ 1 := by
  unfold factor
  rw [along_div,along_repr,along_repr,← mul_div_assoc]
  change (along U F.F.mass * B.σ) / K ≪ₐ 1
  rw [F.total]
  exact Sample.relative ha

end Chart
end Tape
end IntervalChain
end STLC3
