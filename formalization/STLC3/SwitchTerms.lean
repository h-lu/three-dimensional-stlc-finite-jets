/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchPlane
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

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Visit
namespace Adjoins
variable (h : f.Adjoins j j') {σ l₀ h₀ : Value tiny} {T : Value tiny}
include h


lemma valid (he : (f.spot C j 1).Cancel (C.vector (i j)) (C.vector (i j')) σ l₀ h₀)
    (ha : σ ≲ₐ 1) (hl : l₀ ≲ₐ 1) (hr : h₀ ≲ₐ 1) :
    (h.vary σ l₀ h₀).Valid f tiny id (fun _ => 1) C.normal := by
  refine ⟨⟨h.before,h.next⟩,h.cancel he,?_⟩
  let p := h.vary σ l₀ h₀
  have hh : along tiny (fun s => |p.l s|+|p.h s|+|p.σ s|) ≲ₐ 1 := by
    simp only [p,vary,along_add,along_abs,along_repr]
    exact (abs_sum hl hr).add (Dominated.abs_left.mpr ha)
  obtain ⟨L,hL,ht⟩ := at_most hh
  refine ⟨L,zero_le_one.trans hL,?_⟩
  filter_upwards [ht] with s hs
  rw [mul_one]
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hs,
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hs⟩

lemma expense (hs : f.slotCharge j ≲ₐ T) (ht : f.slotCharge j' ≲ₐ T)
    (σ : Value tiny) (hl : l₀ ≲ₐ 1) (hr : h₀ ≲ₐ 1) :
    (h.vary σ l₀ h₀).cost f ≲ₐ T := by
  unfold Switch.cost Switch.expense
  simp only [vary,along_add,along_mul,along_abs,along_repr,id_eq]
  exact (hs.mul_bound (Dominated.abs_left.mpr hl)).add (ht.mul_bound (Dominated.abs_left.mpr hr))

lemma diagonal (C : Lens V) (σ l₀ h₀ : Value tiny) :
    (h.vary σ l₀ h₀).gain f =
      l₀*h₀*(f.spot C j 1).bracket (C.vector (i j)) (C.vector (i j')) := by
  rw [← Record.skew C h]
  have he : along tiny (fun s => f.intervening s j j') = 0 := along_eq.mpr (h.no_gap.filter_mono tiny_le)
  unfold Switch.gain Switch.diagonal
  simp only [id_eq,vary,along_sub,along_mul,along_repr,he,mul_zero,sub_zero]

end Adjoins
end Hierarchy.Family

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d e : Value tiny} 


def Feasible (S : Spot) (Y W : Space → Space) (R : Value tiny) :=
  ∃ σ a b, S.Cancel Y W σ a b ∧ σ ≲ₐ 1 ∧ a ≲ₐ 1 ∧ b ≲ₐ 1 ∧
    (1 ≲ₐ a ∨ 1 ≲ₐ b) ∧ a*b*S.bracket Y W ≲ₐ R

lemma Feasible.swap (h : S.Feasible Y W R) : S.Feasible W Y R := by
  obtain ⟨σ,a,b,⟨hx,hy⟩,hs,ha,hb,hh,hc⟩ := h
  refine ⟨σ,b,a,⟨by rwa [add_right_comm],by rwa [add_right_comm]⟩,hs,hb,ha,hh.symm,?_⟩
  rw [mul_comm b,bracket,← neg_sub,mul_neg,Dominated.neg_left]
  exact hc

end Spot
end FastSector

end STLC3
