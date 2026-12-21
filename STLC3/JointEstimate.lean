/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SeparateAmounts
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

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {N : Value tiny}

namespace Joint
variable (J : S.Joint D P₀ i j T M N)
include J


lemma symm : D.Joint S P₀ j i M T N :=
  ⟨J.right,J.left,J.close.symm,fun h => J.different h.symm⟩

lemma shift (hg : P₀.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R) :
    M*C.l₀ j D ≲ₐ R :=
  J.right.next_control J.left.toCharged J.close.symm hg hr ht

lemma equation (hg : P₀.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R) :
    (scalar tiny (P₀.B i)*P₀.G S + T*C.l₀ i S) -
      (scalar tiny (P₀.B j)*P₀.G S + M*C.l₀ j D) ≪ₐ R := by
  have hd := J.left.control R hg hr ht
  have hx := J.right.q_formula ((J.close.profile P₀).lower.trans hg)
    ((J.close.radial.lower.mul_left _).trans hr) (J.shift hg hr ht)
  apply (J.left.q_formula hg hr ht).reverse.step
  apply (J.close.symm.signed C (no_size _) hd).2.reverse.step
  apply hx.step
  rw [add_sub_add_right_eq_sub,← mul_sub]
  exact Faint.unit_mul (scalar_size _ _) ((J.close.profile P₀).symm.error.trans hg)

lemma left_bound (hg : P₀.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) :
    T*C.l₀ i S ≲ₐ R := by
  by_contra hn
  have ht := smaller hn
  have hh := J.equation (hg.trans ht.weak) (hr.trans ht.weak) (same _)
  rw [add_sub_add_comm] at hh
  have he := hh.sub ((Faint.unit_mul (scalar_size _ (P₀.B i)) (hg.faint ht)).sub
    (Faint.unit_mul (scalar_size _ (P₀.B j)) (hg.faint ht)))
  rw [add_sub_cancel_left] at he
  exact J.different (Equivalent.symm he.reverse)

theorem join (hg : P₀.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) :
    T*C.l₀ i S ≲ₐ R ∧ M*C.l₀ j D ≲ₐ R :=
  ⟨J.left_bound hg hr,J.shift hg hr (J.left_bound hg hr)⟩

lemma equal (hg : P₀.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) (he : P₀.B i = P₀.B j) :
    T*C.l₀ i S ≪ₐ R ∧ M*C.l₀ j D ≪ₐ R := by
  have hh := J.equation hg hr (J.left_bound hg hr)
  rw [he,add_sub_add_left_eq_sub] at hh
  have ht : T*C.l₀ i S ≪ₐ R := by
    by_contra hn
    exact J.different (Equivalent.symm (hh.reverse.trans
      (Classical.byContradiction fun ha => hn (smaller ha))))
  exact ⟨ht,by simpa only [sub_add_cancel] using hh.reverse.add ht⟩

end Joint
end Spot
end FastSector

end STLC3
