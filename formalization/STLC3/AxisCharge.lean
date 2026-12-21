/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RoleOrder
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
def weight (C : Lens V) (i j : Label m) :=
  |C.side i (V.height i)| * 2 / C.speed (j,false) / C.speed (i,true)

lemma speed_nn (C : Lens V) (d : Label m × Bool) : 0 ≤ C.speed d := abs_nonneg _
lemma weight_nn (C : Lens V) (i j : Label m) : 0 ≤ C.weight i j :=
  div_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by norm_num)) (C.speed_nn _)) (C.speed_nn _)

lemma weight_const (C : Lens V) (i j : Label m) :
    scalar tiny (C.weight i j) =
      |scalar tiny (C.side i (V.height i))| * 2 / scalar tiny (C.speed (j,false)) /
        scalar tiny (C.speed (i,true)) := rfl
end Lens
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Report
variable (h : S.Report P₀) (hv : P₀.Valid)
include h hv


lemma cross_bound (hi : (i,true) ∈ P₀.roles) (hj : (j,false) ∈ P₀.roles)
    (hq : |S.Q C| ≤ 2*(a*C.l₀ j S)) :
    C.d₀ i S*S.size V i* |S.py| ≤ (2/scalar tiny (C.speed (j,false)) /
      scalar tiny (C.speed (i,true))) * (a*S.x) := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h.axis_cross hv hi hj hq) (h.weight hv hi).le).trans
  rw [← show C.d₀ i S = C.unit (i,true) S from rfl,C.d_eq,C.speed_h]
  exact le_of_eq (by ring)

lemma coefficient (hi : (i,true) ∈ P₀.roles) (hj : (j,false) ∈ P₀.roles)
    (hq : |S.Q C| ≤ 2*(a*C.l₀ j S)) :
    |C.d₀ i S*(scalar tiny (C.side i (V.height i))*S.size V i)*S.py| ≤
      scalar tiny (C.weight i j)*(a*S.x) := by
  have hs : 0 < C.d₀ i S := h.weight hv hi
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (h.grade hi hj).2,
    C.weight_const,mul_left_comm, mul_assoc |scalar tiny _|]
  apply (mul_le_mul_of_nonneg_left (h.cross_bound hv hi hj hq) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

lemma cross_size (hi : (i,true) ∈ P₀.roles) (hj : (j,false) ∈ P₀.roles)
    (hq : |S.Q C| ≤ 2*(a*C.l₀ j S)) (ht : a*S.x ≲ₐ R) :
    C.d₀ i S*S.size V i*S.py ≲ₐ R := by
  have hw : 2/scalar tiny (C.speed (j,false)) / scalar tiny (C.speed (i,true)) ≲ₐ 1 :=
    scalar_size tiny (2/C.speed (j,false)/C.speed (i,true))
  have hs : 0 < C.d₀ i S := h.weight hv hi
  apply (via _).trans (hw.unit_mul ht)
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (h.grade hi hj).2]
  exact h.cross_bound hv hi hj hq

end Report
end Spot
end FastSector

end STLC3
