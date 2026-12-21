/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y r : ℝ} {q p : Space} {t : ℕ}

namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}
namespace Laws
variable (h : D.Laws t Y)
include h

lemma dual_zero (hr : r ∈ Icc (0:ℝ) 1)
    (hv : D.v ν m r = 0) (hh : D.h ν m r = 0) : D.p r = (0,0,1) := by
  have hx := h.x r hr
  have hn := (Real.rpow_pos_of_pos hx m).ne'
  have hy : (D.p r).2.1 = 0 := by
    rw [Piece.h,reducedH,neg_eq_zero,div_eq_zero_iff] at hh
    exact (mul_eq_zero.mp (hh.resolve_right hn)).resolve_left (Real.rpow_pos_of_pos hx ν).ne'
  rw [v,reducedV,moment_eq,hy,mul_zero,add_zero,div_eq_zero_iff] at hv
  exact Prod.ext ((mul_eq_zero.mp (hv.resolve_right hn)).resolve_left hx.ne')
    (Prod.ext hy (h.unit r hr))

end Laws
end Piece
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
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode



def Zero (D : Piece) (ρ : ℝ) := D.p ρ = (0,0,1) ∧ (D.q ρ).2.2 = 0

lemma zero_of_dual (Z : h.Blowup A C w l r t L p)
    (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) (hp : (Z.piece j).p ρ = (0,0,1)) :
    Zero (Z.piece j) ρ := by
  refine ⟨hp,?_⟩
  rcases (Z.laws hj).height ρ hρ with ht|ht
  · have he := Z.magnitude.euler Z.fare Z.window A hj hρ ht
    change _ * ((Z.piece j).p ρ).1 + _ * ((Z.piece j).p ρ).2.1 +
      w.ratio L * ((Z.piece j).q ρ).2.2 = 0 at he
    rw [hp] at he
    simpa [(w.ratio_pos (w.ypos.trans_le Z.magnitude.width)).ne'] using he
  exact ht

namespace Single
variable (S : Z.Single c e T d) (ht : GroupLimit X D B) (he : c + 3 ≤ e)
include S ht he

lemma zero (hj : h.Present c e j) (hρ : ρ ∈ Icc (0:ℝ) 1) : Zero (Z.piece j) ρ := by
  obtain ⟨hv,hh⟩ := S.reduced ht he hj hρ
  have hp := S.toBand.full hj
  exact Z.zero_of_dual hp hρ ((Z.laws hp).dual_zero hρ hv hh)

lemma zero_poly {d' : Label m} (hd : d' ∈ I) : (Z.model d' hd).c = 0 := by
  have hu := S.upper
  let g : Fin B := ⟨c,by omega⟩
  obtain ⟨y,hy⟩ := h.letter g hd
  let j := h.index g y
  have hj : h.Present c e j := Present.index y le_rfl (show c < e by omega)
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp := S.toBand.full hj
  obtain ⟨hh,hq⟩ := S.zero ht he hj h₀
  have hv := Z.free (S.toBand.inside hj) h₀
  rw [Piece.pay,hh] at hv
  have hx := (Z.laws hp).x 0 h₀
  have hz : ((Z.chosen hp.1).limit ((Z.piece j).q 0)).2.2 = 0 := by
    simpa only [Sheet.dot3,mul_zero,mul_one,zero_add] using hv
  rw [(Z.chosen hp.1).ground_height hq hx] at hz
  have hz' : (Z.mode (i j)).G.eval (Z.point j 0).1 = 0 := by
    rw [Z.chosen_mode hp.1]
    exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos hx _).ne'
  have hm := (S.reg.ht _).zero (S.mem _ hj _ h₀) hz'
  have h' : i j = d' := hy
  rw [h',Z.mode_eq hd] at hm
  exact hm

end Single
end Blowup
end Node
end Hierarchy.Family

end STLC3
