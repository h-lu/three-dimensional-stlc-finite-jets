/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpComparable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart
def comm (t : ℕ) (Y W : Space → Space) (q : Space) :=
  fderiv ℝ W q (PlaneWeight.H t 0 (Y q)) - fderiv ℝ Y q (PlaneWeight.H t 0 (W q))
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
variable {Z : h.Blowup A C w l r t L p}

namespace Jump
variable (J : Z.Jump j j')

def bracket := Sheet.dot3 ((Z.piece j).p 1) (FastSector.comm t (Z.chosen J.first.1).limit
    (Z.chosen J.last.1).limit ((Z.piece j).q 1))

lemma comm_eq : Z.row j (J.pair.comm j) = J.bracket := by
  have hl := left_mem_Icc.mpr J.forward.le
  have hr := right_mem_Icc.mpr J.forward.le
  rw [row,Sheet.rowForm_apply,ScaledPair.comm,J.slope hr,J.slope hl,
    J.velocity hl,J.velocity hr]
  rfl

end Jump
variable (Z)

def Exception (j : Fin n) := ∃ j', ∃ J : Z.Jump j j', 0 < J.bracket

lemma exception_bound (S : Finset (Fin n)) (hs : ∀ j ∈ S, Z.Exception j) :
    S.card ≤ 3 := by
  choose u J hJ using fun x : S => hs x x.property
  have hn : f.covector 0 (C.normal 0) ≠ 0 := by
    rw [C.normal_zero]
    simp [Frame.ez,covector,Frame.normal]
  have hh := ScaledPair.compressed (r := fun x : S => x.val) (t := u)
    (s := id) (M := fun s => s^L) A.actual C.normal_an hn
    (tendsto_id.mono_left tiny_le) (tiny_pos.mono fun _ h => pow_pos h _)
    (fun x => (J x).pair) (fun x => Z.row x.val)
    (fun x y he => (J x).ordered (J y) he)
    (fun x => (J x).comparable) Finset.univ
    (fun x _ => by rw [(J x).comm_eq]; exact hJ x)
  simpa using hh

def exceptions : Finset (Fin n) := by
  classical
  exact Finset.univ.filter Z.Exception

open Classical in
lemma exceptions_le : Z.exceptions.card ≤ 3 :=
  Z.exception_bound _ (fun _ h => (Finset.mem_filter.mp h).2)

open Classical in
lemma regular (J : Z.Jump j j') (hj : j ∉ Z.exceptions) : J.bracket ≤ 0 := by
  apply le_of_not_gt
  intro hn
  apply hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j',J,hn⟩

end Blowup
end Node
end Hierarchy.Family

end STLC3
