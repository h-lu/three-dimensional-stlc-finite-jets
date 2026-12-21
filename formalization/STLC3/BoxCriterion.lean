/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeLimits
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

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}
open FlowWord

def scaled (T : Gauge κ) {o : κ → Option ℕ} (h : (G.inBox V).Fits T o) (C : Set κ) :
    Drawn f (T.portion (G.inBox V) C) G.r where
  idx := G.idx
  order := G.order
  live := G.live
  gap := G.gap
  group := G.group
  χ := V.box.χ
  ψ := V.box.ψ
  coordinates := V.box.coordinates
  zero := V.box.χ_zero
  vertical := by
    change f.covector 0 (fderiv ℝ V.box.ψ 0 F.ez) ≠ 0
    rw [V.box.vertical_inverse]
    simp [Frame.ez,covector,Frame.normal]
  state _ := rfl
  chart x := by
    change Relates _ 0 (X.vertex (i (G.idx x))) (V.box.field (G.letter (G.l x)))
    rw [G.tag]
    exact V.box.relates _
  field _ := V.box.analytic_field _
  units := Eventually.of_forall fun s => F.stretch_ez _ _ s
  positive := by
    change 0 < (along tiny (unitFn T.V))⁻¹
    rw [h.vp]
    exact inv_pos.mpr h.vpos
  size c := by
    change 0 < along tiny (T.clock c) ∧ along tiny (T.clock c) ≲ₐ 1
    rw [h.clock]
    exact ⟨h.dpos _,h.dsmall _⟩
  price := div_eq_inv_mul (along tiny (f.common G.r)) (along tiny (unitFn T.V))

end GroupWord

open IntervalChain FlowWord

/-- A common bound on the number of cycles, independent of the units
and of the actual group length. -/
theorem scaled_criterion (k d : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {κ : Type} [Fintype κ] [Nontrivial κ] {N B D n m : ℕ} {F : Frame}
      {i : Fin n → Label m} {X : System m} {K : ℝ} {b : ℝ≥0} {α μ : ℝ}
      {R : System.Move} {k₀ : ℕ} {f : Family B D F i X univ K} {H : Fan F X}
      (G : GroupWord f κ N) (V : View H) {T : Gauge κ} {o : κ → Option ℕ},
      Fintype.card κ = k → X.Cutoff d → f.Scene b α μ R k₀ →
      (G.inBox V).Calibrated T o → ¬ Blocks univ M (Loaded G.l) := by
  obtain ⟨p,hp,hm⟩ := marked_criterion k d
  obtain ⟨q,hq,hu⟩ := unmarked_criterion k d
  refine ⟨max p q,by omega,?_⟩
  intro κ _ _ N B D n m F i X K b α μ R k₀ f H G V T o hk hd A h hw
  let C := T.marked (G.inBox V)
  let L := T.portion (G.inBox V) C
  let U := G.scaled V T h.toFits C
  have hs : L.T ≪ₐ 1 := Portion.short_of_span (fun x => h.short_span x)
  have ho : Function.Surjective L.l := h.occurs
  by_cases he : C.Nonempty
  · have hg : L.Geometry d :=
      ⟨U.reduced,U.linked,fun x => h.checked he x _,U.closure ho hd,hs⟩
    exact hm L hk hg (h.budget C) (h.marks he) (fun x y _ hh => h.costly x y hh)
      A.actual A.law U (hw.portion (le_max_left ..))
  obtain ⟨a,ha,hv⟩ := h.coefficients he
  obtain ⟨c,hc⟩ := h.maximum_clock
  have hh : L.Limits d a (T.clock c) := by
    refine ⟨U.linked,fun x => h.positive_slot c hc x _,U.closure ho hd,hs,
      h.total_width he C,ha,fun x _ hv' => hv x _ (fixed_inside hv'),?_,c,same _⟩
    intro j
    change along tiny (T.clock j) ≲ₐ along tiny (T.clock c)
    rw [h.clock,h.clock]
    exact hc j
  exact hu L hk hh A.actual U (hw.portion (le_max_right ..))

end Hierarchy.Family

end STLC3
