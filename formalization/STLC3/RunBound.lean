/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableLength
public import STLC3.PowerRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Positions FastSector
variable {m : ℕ} {F : Frame} {X : System m}

/-- Choose all power tests before the block sizes and penalties. The
conclusion is uniform over the optimizing families and the control lists. -/
theorem no_runs (H : Fan F X) (hr : AxisChoice.Ready F X) :
    ∃ Ξ : Finset Power, ∀ᶠ M : ℕ in atTop, ∀ᶠ B : ℕ in atTop, ∀ᶠ K : ℝ in atTop,
      ∀ (b : ℝ≥0) (α μ : ℝ) (k : ℕ), ¬Nonempty (Run H Ξ M B K b α μ k) := by
  classical
  obtain ⟨L,Δ,hb⟩ := H.bounds
  obtain ⟨C,hi,_⟩ := H.tests
  let Ξ := C ∪ (H.tracePowers ∪ H.pivotPowers)
  have ho : H.Includes Ξ := hi.mono Finset.subset_union_left
  have ht : H.tracePowers ⊆ Ξ := Finset.subset_union_left.trans Finset.subset_union_right
  have hp : H.pivotPowers ⊆ Ξ := Finset.subset_union_right.trans Finset.subset_union_right
  refine ⟨Ξ,?_⟩
  filter_upwards [eventually_ge_atTop (max H.comparableBound (3 + spaced Δ.card 1))] with M hM
  filter_upwards [group_limit X (alphabet m).length,
    eventually_ge_atTop (spaced 20 (Node.eventSpace m 3)),
    eventually_ge_atTop (spaced 20 (Node.pivotSpace F X L))] with B hg hu hd
  filter_upwards [H.ample L] with K hk
  rintro b α μ k ⟨U⟩
  exact U.stable.short U.scene U.common hr ho ht hp hb hk
    (Nat.add_le_add_left hM _) hg hu hd

end Hierarchy.Family

end STLC3
