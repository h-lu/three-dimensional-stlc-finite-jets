/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortLoss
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
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

namespace Comparison
variable (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W

include A

lemma vanishing (hd : (amountAt f C x) ≪ₐ (P.G (f.spot C z 0))) (hg : (P.G (f.spot C x 1)) ≪ₐ (P.G (f.spot C z 0))) (he : (entryAt f C z) ≪ₐ (P.G (f.spot C z 0))) :
    (P.B (i z)) = 0 := by
  have hv := (Faint.unit_mul (scalar_size tiny (P.B (i x))) hg).add hd
  have hu := (W.balance A).trans (hg.weak.add (same _))
  have ht : (scalar tiny (P.B (i z)))*(P.G (f.spot C z 0)) ≪ₐ (P.G (f.spot C z 0)) := by
    convert (hv.sub hu).sub he using 1
    ring
  by_contra hn
  exact ht.not_ge W.gs_pos.ne' (scalar_factor hn _).2

theorem domination (hk : P.Spread K L) (ha : (P.a:ℝ)*(P.B (i x)) ≠ 0)
    (hd : scalar tiny (P.minimum L (i x))*(P.G (f.spot C x 1)) ≤ (amountAt f C x)) :
    (P.G (f.spot C x 1)) ≲ₐ (amountAt f C x) ∧ (entryAt f C z) ≪ₐ (amountAt f C x) ∧ (amountAt f C x) ≪ₐ (P.G (f.spot C z 0)) ∧ (P.B (i z)) = 0 ∧ P.a < 0 := by
  have hm := (scalar_pos (U := tiny)).mpr (P.minimum_pos L ha)
  have hg := (scalar_factor (P.minimum_pos L ha).ne' _).2.trans
    (below (mul_pos hm W.gl_pos).le hd)
  have hf := W.price_drop A hk ha hd
  have hh : (amountAt f C x) ≪ₐ (P.G (f.spot C z 0)) := by
    apply smaller
    intro hs
    exact unit_of_ne (W.d_pos A).ne' ((W.fee_sort A).small (W.d_pos A).le hf (hg.add hs))
  refine ⟨hg,hf,hh,W.vanishing A hh (hg.faint hh) (hf.trans hh.weak),?_⟩
  by_contra! hn
  exact hh.not_ge W.gs_pos.ne' ((W.increasing_g A hn).trans hg)

lemma threshold_left (ha : 0 < (P.a:ℝ)*(P.B (i x))) :
    scalar tiny (P.minimum L (i x))*(P.G (f.spot C x 1)) ≤ (amountAt f C x) := by
  have he := W.exit_floor A W.left W.start W.complete.before W.complete.first ha
  rw [FastSector.Pattern.minimum,abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_right (scalar_le.mpr (half_le_self (threshold_pos _ ha).le))
    W.gl_pos.le).trans he

end Comparison
end Node
end Hierarchy.Family

end STLC3
