/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReferenceContest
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

open Monom
variable {d : Label m × Bool}

namespace Individual
variable {J : Individual C i}


variable (J : Individual C i)

def scale (S : Spot) (T : Value tiny) :=
  T*S.x + (|J.amount S| + T*C.l₀ i S)

structure Size (J : Individual C i) (S : Spot) (T M : Value tiny) : Prop where
  radius : T*S.x ≲ₐ M
  height : J.amount S ≲ₐ M
  fee : T*C.l₀ i S ≲ₐ M

variable {J}

lemma Size.limit (h : J.Size S T M) : J.scale S T ≲ₐ M :=
  h.radius.add ((Dominated.abs_left.mpr h.height).add h.fee)

lemma Size.trans (h : J.Size S T M) (hu : M ≲ₐ R) : J.Size S T R :=
  ⟨h.radius.trans hu,h.height.trans hu,h.fee.trans hu⟩

lemma size (J : Individual C i) (h : S.Charged P i false T) :
    J.Size S T (J.scale S T) := by
  have ht := mul_pos h.pos h.xp
  have hu : 0 < T*C.l₀ i S := mul_pos h.pos h.positive
  have hp := abs_nonneg (J.amount S)
  have hv := last ht.le (add_nonneg hp hu.le)
  exact ⟨first ht.le (add_nonneg hp hu.le),Dominated.abs_left.mp ((first hp hu.le).trans hv),
    (last hp hu.le).trans hv⟩

lemma positive (J : Individual C i) (h : S.Charged P i false T) : 0 < J.scale S T :=
  add_pos (mul_pos h.pos h.xp) (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos h.pos h.positive))

end Individual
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


lemma Record.charge_end (A : f.Scene b α μ R k) (C : Lens V) (hj : f.Live j) :
    (f.spot C j 1).budget = -f.bill j := by
  rw [Record.budget C hj (right_mem_Icc.mpr zero_le_one),f.bill_after,← along_neg]
  exact along_eq.mpr ((f.charge_end j A.actual hj).filter_mono tiny_le)

end Hierarchy.Family

end STLC3
