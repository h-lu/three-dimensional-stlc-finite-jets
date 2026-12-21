/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpacedBlocks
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
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode


abbrev point (j : Fin n) := (Z.piece j).reading (w.ratio w.y) (w.ratio L)
abbrev active (j : Fin n) := 0 < (Z.piece j).τ

lemma zero_of_inactive (hj : h.InWindow l r j) (hn : ¬Z.active j) :
    (Z.piece j).τ = 0 :=
  le_antisymm (le_of_not_gt hn) (Z.window.time_nn A Z.common Z.ready hj)

lemma present_of_active (hj : h.InWindow l r j) (ha : Z.active j) :
    h.Present l r j :=
  ⟨hj,(Z.window.moving A Z.common Z.ready hj ha).1⟩

lemma point_fixed (hj : h.Present l r j) (hn : ¬Z.active j)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : ρ ∈ Icc (0:ℝ) 1) : Z.point j x = Z.point j ρ :=
  (Z.laws hj).frozen (Z.zero_of_inactive hj.1 hn) _ _ hx hy

lemma advances (hj : h.Present l p.val j) (ha : Z.active j) :
    (Z.point j 0).1 < (Z.point j 1).1 :=
  (Z.scalar hj ha).1.strict (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one

lemma point_bounds (hj : h.Present l p.val j) (hx : x ∈ Icc (0:ℝ) 1) :
    (Z.point j 0).1 ≤ (Z.point j x).1 ∧ (Z.point j x).1 ≤ (Z.point j 1).1 := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  by_cases ha : Z.active j
  · have he := (Z.scalar hj ha).1.strict.monotoneOn
    exact ⟨he h₀ hx hx.1,he hx h₁ hx.2⟩
  rw [Z.point_fixed (Z.whole hj) ha h₀ hx,Z.point_fixed (Z.whole hj) ha h₁ hx]
  exact ⟨le_rfl,le_rfl⟩

lemma angle_order (hj : h.Present l p.val j) (hk : h.Present l p.val j') (he : j < j') :
    (Z.point j 1).1 ≤ (Z.point j' 0).1 := by
  let P := fun u v : Fin n => f.Live u → f.Live v → (Z.point u 1).1 ≤ (Z.point v 0).1
  suffices P j j' from this hj.2 hk.2
  refine interval_induction P j j' ?_ he
  intro u v hu hv huv ih hlu hlv
  have hp := Z.whole (j := u) ⟨hj.1.between hk.1 hu,hlu⟩
  have hq := Z.whole (j := v) ⟨hj.1.between hk.1 hv,hlv⟩
  by_cases hd : ∃ z ∈ Ioo u v, Z.active z
  · obtain ⟨z,hz,hh⟩ := hd
    have hm := hj.1.between hk.1 (t := z) ⟨hu.1.trans hz.1.le,hz.2.le.trans hv.2⟩
    have hl := (Z.present_of_active (hp.1.between hq.1 (Ioo_subset_Icc_self hz)) hh).2
    exact ((ih z hz).1 hlu hl).trans
      ((Z.advances ⟨hm,hl⟩ hh).le.trans ((ih z hz).2 hl hlv))
  have hs := Z.skip hp hq huv (fun z hz => Z.zero_of_inactive
    (hp.1.between hq.1 (Ioo_subset_Icc_self hz)) (fun hh => hd ⟨z,hz,hh⟩))
  exact (hs.u _).le

end Blowup
end Node
end Hierarchy.Family

end STLC3
