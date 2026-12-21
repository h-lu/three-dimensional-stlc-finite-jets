/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable (Z : h.Blowup A C w l r t L p)

include Z in
lemma price_limit (hj : h.Present l p.val j) :
    Tendsto (fun s => f.toll s j * s^(V.δ w (i j)) / s^L) (tiny : Filter ℝ) (𝓝 0) := by
  apply infinitesimal.mp
  rw [along_div,along_mul,along_pow,along_pow,mul_comm]
  exact ((Z.fare.unpriced hj).trans (grain_below Z.magnitude.cost)).ratio_small
    (pow_ne_zero _ grain_pos.ne')

def row (j : Fin n) := Sheet.rowForm ((Z.piece j).p 1)

variable {Z}
namespace Jump
variable (J : Z.Jump j j')

lemma comparable : J.pair.Comparable C.normal (fun s => s^L) (Z.row j) := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hn := Z.normalized J.first
  refine ⟨⟨J.left.2,J.right.2⟩,Record.dual_limit hn,Z.price_limit J.left,Z.price_limit J.right,
    view F,Record.column f C j w L,view F (w.ray ((Z.piece j).q 1)),
    ⟨Record.radial_direction hn,Record.vertical_direction hn⟩,Record.column_limit hn,?_⟩
  have hp : (0:ℝ) < w.x := by exact_mod_cast w.positive
  rw [ray_det,ray_det,J.velocity (left_mem_Icc.mpr J.forward.le),
    J.velocity (right_mem_Icc.mpr J.forward.le)]
  refine mul_pos (mul_pos hp (Z.wind J.first J.source h₁)) (mul_pos hp ?_)
  rw [J.linked.1]
  exact Z.wind J.last J.target h₀

end Jump
end Blowup
end Node
end Hierarchy.Family

end STLC3
