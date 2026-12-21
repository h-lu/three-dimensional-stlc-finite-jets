/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SeparatedZone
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


namespace Lens
def sign (C : Lens V) := scalar tiny C.ε

lemma sign_sq (C : Lens V) : C.sign * C.sign = 1 := congrArg (scalar tiny) C.ε_sq
lemma sign_abs (C : Lens V) : |C.sign| = 1 := by
  rw [sign,← along_const,← along_abs]
  apply along_eq.mpr
  exact Eventually.of_forall fun _ => Fan.sign_abs _

lemma sign_unit (C : Lens V) (x : Value tiny) : C.sign*x ≍ₐ x := scalar_factor C.ε_ne _

end Lens

namespace Spot
variable {S D : Spot}

def Xp (S : Spot) := S.x*S.px
def Yp (S : Spot) := S.y*S.py
def mass (S : Spot) := |S.Xp|+|S.Yp|
def P (S : Spot) (C : Lens V) := -C.sign*S.Xp
def Q (S : Spot) (C : Lens V) := C.sign*S.Yp

lemma xp_size (S : Spot) : S.Xp ≲ₐ S.mass := left_abs _ _
lemma yp_size (S : Spot) : S.Yp ≲ₐ S.mass := right_abs _ _
lemma mass_nn (S : Spot) : 0 ≤ S.mass := add_nonneg (abs_nonneg _) (abs_nonneg _)
lemma p_size (S : Spot) (C : Lens V) : S.P C ≍ₐ S.Xp := by
  rw [P,neg_mul,Equiscale,Dominated.neg_left,Dominated.neg_right]
  exact C.sign_unit _
lemma q_size (S : Spot) (C : Lens V) : S.Q C ≍ₐ S.Yp := C.sign_unit _
lemma mass_eq (S : Spot) (C : Lens V) : S.mass = |S.P C|+|S.Q C| := by
  rw [P,Q,abs_mul,abs_mul,abs_neg,C.sign_abs,one_mul,one_mul]; rfl
lemma project_x (S : Spot) (C : Lens V) : -C.sign * S.P C = S.Xp := by
  rw [P,← mul_assoc,neg_mul_neg,C.sign_sq,one_mul]
lemma project_y (S : Spot) (C : Lens V) : C.sign * S.Q C = S.Yp := by
  rw [Q,← mul_assoc,C.sign_sq,one_mul]

lemma Basic.altitude (h : S.Basic) (hm : S.mass ≲ₐ R) (hb : S.budget ≲ₐ R) :
    S.z ≲ₐ R := by
  have hx := (h.xrate.1.mul_right S.px).trans (S.xp_size.trans hm)
  have hy := (h.yrate.1.mul_right S.py).trans (S.yp_size.trans hm)
  have ht := hb.sub (hx.add hy)
  rw [budget,add_sub_cancel_left] at ht
  apply h.zrate.2.trans
  have he := h.unit.lower.mul_left S.dz
  rw [mul_one] at he
  exact he.trans ht

lemma Basic.euler (h : S.Basic) (hb : S.budget ≪ₐ M) : SmallTail S.z S.mass M :=
  ⟨_,hb,h.altitude (left_abs _ _) (right_abs _ _)⟩

end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

lemma Record.budget_small (A : f.Scene b α μ R k) (C : Lens V) (hj : f.Live j)
    (hρ : ρ ∈ Icc (0:ℝ) 1) : (f.spot C j ρ).budget ≪ₐ f.slotCharge j := by
  rw [Record.budget C hj hρ,← along_eq.mpr (Record.pairing C hj hρ)]
  exact Record.small C A hj hρ

end Hierarchy.Family

end STLC3
