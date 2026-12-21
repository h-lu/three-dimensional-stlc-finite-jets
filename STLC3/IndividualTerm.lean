/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N : Value tiny}

open Monom
variable {d : Label m × Bool}

structure Individual (C : Lens V) (i : Label m) where
  key : ℕ × ℕ
  valid : key ∈ front (support (C.G i)) ∨
    key = (V.height i,0) ∧ ¬ (support (C.G i)).Nonempty

instance (C : Lens V) (i : Label m) : Finite (Individual C i) := by
  have := ((front_finite (support (C.G i))).insert (V.height i,0)).to_subtype
  let f : Individual C i → ↥(insert (V.height i,0) (front (support (C.G i)))) :=
    fun J => ⟨J.key,J.valid.elim Or.inr (fun he => Or.inl he.1)⟩
  apply Finite.of_injective f
  rintro ⟨a,_⟩ ⟨b,_⟩ hh
  obtain rfl : a = b := congrArg Subtype.val hh
  rfl

namespace Individual
variable (J : Individual C i)

def a : ℤ := (J.key.1:ℤ) - V.height i
def b := J.key.2+1
def coeff := Taylor.cell (C.G i) J.key.1 J.key.2
def raw (S : Spot) := scalar tiny J.coeff * val J.key S.x S.y
def amount (S : Spot) := C.l₀ i S * J.raw S
def Leads (S : Spot) := First (support (C.G i)) J.key S.x S.y ∨
  ¬ (support (C.G i)).Nonempty

lemma a_lower : 0 ≤ J.a + V.height i := by unfold a; omega
lemma b_pos : 0 < J.b := Nat.succ_pos _

lemma constant (hf : ¬ (support (C.G i)).Nonempty) :
    J.coeff = 0 ∧ J.a = 0 ∧ J.b = 1 := by
  have he := (J.valid.resolve_left (fun h => hf ⟨_,h.1⟩)).1
  refine ⟨Classical.byContradiction fun hh => hf ⟨J.key,hh⟩,?_,?_⟩ <;> simp [a,b,he]

lemma congr (hx : S.x ∼ₐ D.x) (hy : S.y ∼ₐ D.y) : J.amount S ∼ₐ J.amount D := by
  unfold amount raw
  rw [C.l_eq,C.l_eq]
  exact ((hy.div (hx.pow _)).div (equivalent_self _)).mul
    ((val_equiv _ hx hy).mul_left _)

lemma factored (S : Spot) : J.amount S =
    scalar tiny (J.coeff/C.speed (i,false)) *
      (S.x^J.key.1 * S.y^J.b / S.x^V.height i) := by
  have hs : scalar tiny (J.coeff/C.speed (i,false)) =
      scalar tiny J.coeff / scalar tiny (C.speed (i,false)) := rfl
  rw [amount,C.l_eq,raw,hs,Lens.speed_v,val,b,pow_succ]
  simp only [div_eq_mul_inv]
  ring

end Individual
end FastSector

end STLC3
