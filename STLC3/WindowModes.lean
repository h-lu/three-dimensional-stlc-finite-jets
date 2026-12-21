/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScalarPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
open PlaneWeight
namespace Model
variable (A : C.Model w t L i) {v : Space}

def mode : Mode := ⟨A.U,A.F₀,A.c⟩

lemma represents (hd : 0 < V.δ w i) : A.mode.Represents t
    (w.ratio w.y) (w.ratio L) (w.ratio (V.δ w i)) A.limit :=
  fun _ hv hx => ⟨A.limit_an hv,A.formula hd hv hx⟩

end Model
end Lens
end FastSector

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

def mode (d : Label m) : Mode := by
  classical
  exact if hd : d ∈ I then (Z.model d hd).mode else ⟨0,0,0⟩

lemma mode_eq (hd : d ∈ I) : Z.mode d = (Z.model d hd).mode := by simp [mode,hd]

lemma chosen_mode (hj : h.InWindow l r j) : Z.mode (i j) = (Z.chosen hj).mode :=
  Z.mode_eq (hj.mem Z.window.bound)

lemma represents (hj : h.Present l r j) (ht : 0 < (Z.piece j).τ) :
    (Z.mode (i j)).Represents t (w.ratio w.y) (w.ratio L) (w.ratio (V.δ w (i j)))
      (Z.chosen hj.1).limit := by
  rw [Z.chosen_mode hj.1]
  exact (Z.chosen _).represents (Z.window.moving A Z.common Z.ready hj.1 ht).2

lemma scalar (hj : h.Present l p.val j) (ht : 0 < (Z.piece j).τ) :
    (Z.piece j).Scalar (w.ratio w.y) (w.ratio L) ∧
      (Z.piece j).Solves (w.ratio w.y) (w.ratio L) (Z.mode (i j)) :=
  (Z.laws (Z.whole hj)).scalar (Z.represents (Z.whole hj) ht) ht
    (fun _ hr => Z.free hj hr) (fun _ hr => Z.wind (Z.whole hj) ht hr)

lemma test (hj : h.Present l p.val j) (hd : 0 < V.δ w (i j)) :
    (Z.piece j).Fits (w.ratio w.y) (w.ratio L) (Z.mode (i j)) := by
  rw [Z.chosen_mode (Z.whole hj).1]
  exact fun _ hr => (Z.laws (Z.whole hj)).constraint hr
    ((Z.chosen _).represents hd) (Z.free hj hr)

lemma switch_order (J : Z.Jump j j') (he : j ∉ Z.exceptions) :
    ((Z.mode (i j)).force (Z.mode (i j')) (w.ratio w.y) (w.ratio L)).eval
      ((Z.piece j).u (w.ratio w.y) 1) ≤ 0 := by
  have hr := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine (Z.laws J.first).bracket_order hr (Z.represents J.first J.source)
    (Z.represents J.last J.target) (fun _ h' => Z.free J.left h') ?_
    (Z.wind J.first J.source hr) J.source (Z.regular J he)
  rw [Piece.pay,J.linked.1,J.linked.2]
  exact Z.free J.right (left_mem_Icc.mpr zero_le_one)

end Blowup
end Node
end Hierarchy.Family

end STLC3
