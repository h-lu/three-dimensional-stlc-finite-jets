/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LongSpeed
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
open IntervalChain FlowWord

/-- The threshold is uniform over frames, views and all choices of the
time and price parameters of the minimizing family. -/
structure GroupLimit (X : System m) (D B : ℕ) : Prop where
  two : 2 ≤ B
  reject : ∀ {n : ℕ} {F : Frame} {i : Fin n → Label m} {K : ℝ} {b : ℝ≥0} {α μ : ℝ}
    {R : System.Move} {k : ℕ} {f : Family B D F i X univ K} {a : ℕ} {I : List (Label m)}
    {H : Fan F X}, f.Scene b α μ R k → ∀ (h : f.Node a I) (g : Fin B) (V : View H)
    {T : Gauge (Fin I.length)} {o : Fin I.length → Option ℕ},
    ¬ ((h.group g).inBox V).Calibrated T o

theorem group_limit (X : System m) (D : ℕ) : ∀ᶠ B : ℕ in atTop, GroupLimit X D B := by
  obtain ⟨d,hd⟩ := X.cutoff
  choose M _ hM using fun p : Fin (D+1) => scaled_criterion p.val d
  obtain ⟨L,hL⟩ := Finite.bddAbove_range M
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 2] with B hB hb
  refine ⟨hb,?_⟩
  intro n F i K b α μ R k f a I H A h g V T o he
  have := Fin.nontrivial_iff_two_le.mpr h.size
  let p : Fin (D+1) := ⟨I.length,Nat.lt_succ_of_le h.size_bound⟩
  have ht : M p ≤ B := (hL (mem_range_self p)).trans hB
  exact hM p (h.group g) V (Fintype.card_fin _) hd A he ((h.loaded g).portion ht)

namespace Node
variable {h : f.Node a I} {V : View H} {C : Finset Power} {ν : Power}

lemma Window.small_drift (W : h.Window V l r) (hl : l ≤ g.val) (hg : g.val < r)
    (he : h.Long V l r) : ((h.group g).inBox V).SmallDrift (V.order ∘ I.get) := by
  intro d x u hu
  let G := h.group g
  have hq := G.contained (fun x => InWindow.index x hl hg) x hu
  have hh := he _ (List.get_mem I d) _ hq
  rw [G.box_x_abs,abs_of_pos (W.rad_pos hq)]
  have hy := G.box_y_abs V x u
  constructor
  · intro hd
    rw [← Faint.abs_right,hy,Faint.abs_right]
    exact hh.1 ((G.box_fast V d).mp hd)
  intro hd
  rw [← Dominated.abs_right,hy,Dominated.abs_right]
  exact hh.2 (not_ne_iff.mp (fun h' => (G.box_fast V d).mpr h' hd))

theorem Window.not_long (W : h.Window V l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (ht : GroupLimit X D B) (hp : l < r) : ¬ h.Long V l r := by
  let g : Fin B := ⟨l,hp.trans_le W.bound⟩
  obtain ⟨e,_,hf⟩ := W.fast_group A hc hr (g := g) le_rfl hp
  intro he
  obtain ⟨T,ha⟩ := hf.long_calibrated (W.small_drift (g := g) le_rfl hp he)
    (h.group_repeated g V ht.two)
  exact ht.reject A h g V ha

theorem Stable.two_cases (S : h.Stable V C l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (ht : GroupLimit X D B) (hi : H.Includes C) (hp : l < r) :
    (∃ ν ∈ C, h.Comparable V ν l r) ∨ h.SeparatedPowers V C l r :=
  (S.alternatives A hr hi).resolve_left (S.toWindow.not_long A hc hr ht hp)

end Node
end Hierarchy.Family

end STLC3
