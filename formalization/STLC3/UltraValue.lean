/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Order.Filter.FilterProduct
public import STLC3.ArchCalc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {α : Type} {U : Ultrafilter α} {x y z : α → ℝ} {r s : ℝ}

/-- Real values along a fixed ultrafilter, retaining all scales. -/
def Value {α : Type} (U : Ultrafilter α) := Germ (U : Filter α) ℝ

instance : _root_.Field (Value U) :=
  inferInstanceAs (_root_.Field (Germ (U : Filter α) ℝ))

instance : LinearOrder (Value U) :=
  inferInstanceAs (LinearOrder (Germ (U : Filter α) ℝ))

instance : IsStrictOrderedRing (Value U) :=
  inferInstanceAs (IsStrictOrderedRing (Germ (U : Filter α) ℝ))

def along (U : Ultrafilter α) (f : α → ℝ) : Value U := (f : Germ (U : Filter α) ℝ)

def scalar (U : Ultrafilter α) (r : ℝ) := along U (fun _ => r)

lemma choose_value (t : Value U) : ∃ f : α → ℝ, along U f = t :=
  Germ.inductionOn (p := fun t => ∃ f : α → ℝ, along U f = t) t fun f => ⟨f,rfl⟩

def repr (t : Value U) : α → ℝ := (choose_value t).choose

@[simp] lemma along_repr (t : Value U) : along U (repr t) = t :=
  (choose_value t).choose_spec

lemma along_eq : along U x = along U y ↔ ∀ᶠ i in U, x i = y i := Germ.coe_eq

lemma along_le : along U x ≤ along U y ↔ ∀ᶠ i in U, x i ≤ y i := Germ.coe_le

lemma along_lt : along U x < along U y ↔ ∀ᶠ i in U, x i < y i := Germ.coe_lt

lemma along_pos : 0 < along U x ↔ ∀ᶠ i in U, 0 < x i := Germ.coe_pos

lemma along_nn : 0 ≤ along U x ↔ ∀ᶠ i in U, 0 ≤ x i :=
  along_le (x := fun _ => 0)

@[simp] lemma along_zero (U : Ultrafilter α) : along U (fun _ => 0) = 0 := rfl

@[simp] lemma along_one (U : Ultrafilter α) : along U (fun _ => 1) = 1 := rfl

lemma along_add (U : Ultrafilter α) (x y : α → ℝ) :
    along U (fun i => x i + y i) = along U x + along U y := rfl

lemma along_sub (U : Ultrafilter α) (x y : α → ℝ) :
    along U (fun i => x i - y i) = along U x - along U y := rfl

lemma along_mul (U : Ultrafilter α) (x y : α → ℝ) :
    along U (fun i => x i * y i) = along U x * along U y := rfl

lemma along_div (U : Ultrafilter α) (x y : α → ℝ) :
    along U (fun i => x i / y i) = along U x / along U y := rfl

lemma along_pow (U : Ultrafilter α) (x : α → ℝ) (n : ℕ) :
    along U (fun i => x i ^ n) = along U x ^ n := rfl

lemma along_neg (U : Ultrafilter α) (x : α → ℝ) :
    along U (fun i => -x i) = -along U x := rfl

lemma along_abs (U : Ultrafilter α) (x : α → ℝ) :
    along U (fun i => |x i|) = |along U x| :=
  (Germ.abs_def (φ := U) (x : Germ (U : Filter α) ℝ)).symm

lemma along_max (U : Ultrafilter α) (x y : α → ℝ) :
    along U (fun i => max (x i) (y i)) = max (along U x) (along U y) :=
  (Germ.max_def (φ := U) (x : Germ (U : Filter α) ℝ) y).symm

lemma along_nat (U : Ultrafilter α) (n : ℕ) : along U (fun _ => (n:ℝ)) = (n:Value U) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.cast_succ,along_add,along_one,ih]

lemma along_num (U : Ultrafilter α) (n : ℕ) [n.AtLeastTwo] :
    along U (fun _ => (ofNat(n):ℝ)) = (ofNat(n):Value U) := by
  simpa only [Nat.cast_ofNat] using along_nat U (OfNat.ofNat n)

lemma along_const (U : Ultrafilter α) (r : ℝ) : along U (fun _ => r) = scalar U r := rfl

lemma scalar_le : scalar U r ≤ scalar U s ↔ r ≤ s :=
  along_le.trans eventually_const

lemma scalar_pos : 0 < scalar U r ↔ 0 < r := along_pos.trans eventually_const

lemma scalar_size (U : Ultrafilter α) (r : ℝ) : scalar U r ≲ₐ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_ge |r|
  refine ⟨n,?_⟩
  rw [abs_one,mul_one,scalar,← along_abs,← along_nat]
  exact scalar_le.mpr hn

lemma scalar_unit (U : Ultrafilter α) (hr : 0 < r) : (1:Value U) ≲ₐ scalar U r := by
  have he := (scalar_size U r⁻¹).mul_right (scalar U r)
  have hs : scalar U r⁻¹ * scalar U r = 1 := by
    change scalar U (r⁻¹*r) = 1
    rw [inv_mul_cancel₀ hr.ne']
    rfl
  rwa [hs,one_mul] at he

end Scale
end STLC3
