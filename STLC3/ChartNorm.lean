/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ColumnChain
public import STLC3.ChartSide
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

variable [Fintype κ] [Fintype D]


def entries (B : Tape ι κ (Value U)) (D : Set κ) (c : κ → Value U) (x : ι) (i : Ω) :=
  vec (fun j : D => Scale.repr (B.column c j x) i)

def length (B : Tape ι κ (Value U)) (D : Set κ) [Fintype D] (c : κ → Value U) (x : ι) :=
  along U (fun i => ‖B.entries D c x i‖)

omit [LinearOrder ι] [Fintype κ] [Fintype D] in
lemma entry (B : Tape ι κ (Value U)) (c : κ → Value U) (x : ι) (j : D) :
    along U (fun i => B.entries D c x i j) = B.column c j x := along_repr _

omit [LinearOrder ι] [Fintype κ] in
lemma unit_entry (B : Tape ι κ (Value U)) (c : κ → Value U) (x : ι) (j : D) :
    along U (fun i => unit (B.entries D c x i) j) = B.component c (B.length D c) x j := by
  rw [component,div_eq_inv_mul,← B.entry c x j]
  change along U (fun i => ‖B.entries D c x i‖⁻¹*B.entries D c x i j) = _
  rw [along_mul]
  rfl

lemma read_lower [Nonempty D] (v : Ω → EuclideanSpace ℝ D) :
    ∃ j : D, along U (fun i => ‖v i‖) ≤
      (Fintype.card κ : Value U)* |along U (fun i => v i j)| := by
  have he : ∀ᶠ i in U, ∃ j : D, ‖v i‖ ≤ Fintype.card κ * |v i j| := by
    refine Eventually.of_forall fun i => ?_
    obtain ⟨j,hj⟩ := vec_lower (v i)
    exact ⟨j,hj.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fintype.card_le_of_injective (fun j : D => (j:κ)) Subtype.val_injective)) (abs_nonneg _))⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  refine ⟨j,?_⟩
  rwa [← along_nat,← along_abs,← along_mul,along_le]

lemma read_diff [Nonempty D] (v w : Ω → EuclideanSpace ℝ D)
    (h : ∀ j : D, along U (fun i => v i j) - along U (fun i => w i j) ≪ₐ H) :
    along U (fun i => ‖v i‖) - along U (fun i => ‖w i‖) ≪ₐ H := by
  have hu : |along U (fun i => ‖v i‖) - along U (fun i => ‖w i‖)| ≤
      along U (fun i => ‖v i-w i‖) := by
    rw [← along_sub,← along_abs,along_le]
    exact Eventually.of_forall fun _ => abs_norm_sub_norm_le _ _
  obtain ⟨j,hj⟩ := read_lower (U := U) (fun i => v i-w i)
  have he : along U (fun i => (v i-w i) j) ≪ₐ H := h j
  exact (via (hu.trans hj)).faint
    (((finite_scalar _).bounded _).faint (Faint.abs_left.mpr he))

omit [LinearOrder ι] in
theorem magnitude [Nonempty D] (B : Tape ι κ (Value U)) (c : κ → Value U) :
    B.Magnitude D c (B.length D c) (Fintype.card κ) := by
  refine ⟨fun x => along_nn.mpr (Eventually.of_forall fun _ => norm_nonneg _),?_,?_,?_⟩
  · intro j hj x
    rw [← B.entry c x (⟨j,hj⟩ : D),← along_abs,length,along_le]
    exact Eventually.of_forall fun _ => vec_coord _ _
  · intro x
    obtain ⟨j,hj⟩ := read_lower (U := U) (B.entries D c x)
    rw [B.entry] at hj
    exact ⟨j,j.property,hj⟩
  intro x y K hk
  exact read_diff (B.entries D c y) (B.entries D c x)
    (fun j => by rw [B.entry,B.entry]; exact hk _ j.property)

end Tape
end IntervalChain
end STLC3
