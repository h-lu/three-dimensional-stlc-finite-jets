/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlatDerivative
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
variable {Z : h.Blowup A C w l r t L p}
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode


open Transport.Sheet

def Flat (Z : h.Blowup A C w l r t L p) := ∀ d, ∀ hd : d ∈ I, (Z.model d hd).c = 0

namespace Flat
variable (hZ : Z.Flat)
include hZ

lemma zero_height (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hz : ((Z.piece j).q ρ).2.2 = 0) :
    ((Z.chosen hj.1).limit ((Z.piece j).q ρ)).2.2 = 0 := by
  have hc : (Z.chosen hj.1).c = 0 := hZ _ _
  rw [(Z.chosen hj.1).ground_height hz ((Z.laws hj).x _ hρ),hc,Polynomial.eval_zero,mul_zero]

lemma second (hj : h.Present l r j) (ha : Z.active j)
    (hx : x ∈ Icc (0:ℝ) 1) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    ((Z.piece j).p x).2.1 = ((Z.piece j).p ρ).2.1 := by
  have hd := (Z.window.moving A Z.common Z.ready hj.1 ha).2
  have hl := Z.laws hj
  refine constant_on_segment (u := fun u => ((Z.piece j).p u).2.1) ?_ hx hρ
  intro u hu
  have he := hl.adjoint u hu (0,1,0)
  have hv := (Z.chosen hj.1).flat_y hd (hZ _ _) (hl.height u hu) (hl.x u hu)
  rw [show PlaneWeight.H t 0 (0,1,0) = (0,1,0) by simp [H_eq],hv] at he
  have hh : (deriv (Z.piece j).p u).2.1 = 0 := by simpa [dot3] using he
  rw [← hh]
  exact snd3.hasFDerivAt.comp_hasDerivAt u (hl.dual_deriv hu)

lemma transport (hj : h.Present l r j)
    (hx : x ∈ Icc (0:ℝ) 1) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hz : (Z.piece j).p x = (0,0,1)) : (Z.piece j).p ρ = (0,0,1) := by
  by_cases ha : Z.active j
  case neg => exact ((Z.laws hj).fixed (Z.zero_of_inactive hj.1 ha) hρ hx).2.trans hz
  have hd := (Z.window.moving A Z.common Z.ready hj.1 ha).2
  have hl := Z.laws hj
  have hy : ∀ u ∈ Icc (0:ℝ) 1, ((Z.piece j).p u).2.1 = 0 := by
    intro u hu
    rw [hZ.second hj ha hu hx,hz]
  refine Prod.ext ?_ (Prod.ext (hy _ hρ) (hl.unit _ hρ))
  refine (constant_on_segment (u := fun u => ((Z.piece j).p u).1) ?_ hρ hx).trans
    (congrArg Prod.fst hz)
  intro u hu
  have he := hl.adjoint u hu (1,0,0)
  obtain ⟨h₁,h₂⟩ := (Z.chosen hj.1).flat_x hd (hZ _ _) (hl.height u hu) (hl.x u hu)
  rw [show PlaneWeight.H t 0 (1,0,0) = (1,0,0) by simp [H_eq]] at he
  have hh : (deriv (Z.piece j).p u).1 = 0 := by simpa [dot3,h₁,h₂,hy u hu] using he
  rw [← hh]
  exact fst3.hasFDerivAt.comp_hasDerivAt u (hl.dual_deriv hu)

end Flat
end Blowup
end Node
end Hierarchy.Family

end STLC3
