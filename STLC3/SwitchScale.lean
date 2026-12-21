/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledStrict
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

lemma valid_scale (h : f.Adjoins j j') {σ a b S : Value tiny}
    (hs : 0 ≤ S) (he : (f.spot C j 1).Cancel (C.vector (i j)) (C.vector (i j')) σ a b)
    (ha : σ ≲ₐ S) (hl : a ≲ₐ 1) (hr : b ≲ₐ 1) :
    (h.vary σ a b).Valid f tiny id (Scale.repr S) C.normal := by
  refine ⟨⟨h.before,h.next⟩,h.cancel he,?_⟩
  let p := h.vary σ a b
  have hh : along tiny (fun s => |p.l s|+|p.h s|) ≲ₐ 1 := by
    simp only [p,vary,along_add,along_abs,along_repr]
    exact abs_sum hl hr
  have hv : along tiny p.σ ≲ₐ along tiny (Scale.repr S) := by
    simpa only [p,vary,along_repr] using! ha
  have hn : 0 ≤ along tiny (Scale.repr S) := by rwa [along_repr]
  obtain ⟨L,hL,ht⟩ := at_most hh
  obtain ⟨N,hN⟩ := dominated_iff.mp hv
  refine ⟨L+N,add_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg _),?_⟩
  filter_upwards [ht,hN,along_nn.mp hn] with s hs hu hw
  rw [abs_of_nonneg hw] at hu
  exact ⟨hs.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),hu.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hL)) hw)⟩

end Adjoins
end Hierarchy.Family

end STLC3
