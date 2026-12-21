/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleMatrix
public import STLC3.Compressed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

namespace ScaledPair
variable (A : ScaledPair f u s j k E)

open Turn
variable {M σ L H : α → ℝ} {Z : Field} {V W : α → E → E}
    {π : E →L[ℝ] Plane} {J : α → E} {p : E →L[ℝ] ℝ}

variable {G : Plane}

variable [FiniteDimensional ℝ E]

/-- Recover the limit formulation directly from bounds at the actual end
of the first slot and start of the second. -/
lemma comparable_of_bounds {ε C : ℝ} (hc : A.Coordinates Z π J)
    (hl : f.Live j ∧ f.Live k)
    (hi : Tendsto (fun a => f.toll (s a) j * A.d j a / M a) (u : Filter α) (𝓝 0))
    (hk : Tendsto (fun a => f.toll (s a) k * A.d k a / M a) (u : Filter α) (𝓝 0))
    (hb : ∀ᶠ a in u, ‖A.dual M a‖ ≤ C ∧ ‖π (J a)‖ ≤ C)
    (hε : 0 < ε)
    (ha : ∀ᶠ z in Tame.Preparation.box u E, A.φ z = f.entry k (s z.1) →
       ε ≤ det (π (J z.1)) (π (A.U j (z.1,0))) * det (π (J z.1)) (π (A.U k z))) :
    ∃ p, A.Comparable Z M p := by
  obtain ⟨p,hp⟩ := bounded_limit (x := A.dual M) (hb.mono fun _ h => h.1)
  obtain ⟨G,hG⟩ := bounded_limit (x := fun a => π (J a)) (hb.mono fun _ h => h.2)
  obtain ⟨r,hr,he⟩ := A.arrive (h := k.val) A.lt le_rfl
  have ht := (π.continuous.tendsto _).comp (A.velocity_limit (left_mem_Icc.mpr A.lt.le))
  have hv := (π.continuous.tendsto _).comp (A.entering hr (right_mem_Icc.mpr A.lt.le))
  have hx := tendsto_id.prodMk (hr.small.comp (Shift.atTime A.time))
  refine ⟨p,hl,hp,hi,hk,π,J,G,hc,hG,hε.trans_le ?_⟩
  apply ge_of_tendsto ((det_limit hG ht).mul (det_limit hG hv))
  filter_upwards [hx.eventually ha,A.position hr he] with a ha he
  exact ha he

end ScaledPair
end Hierarchy.Family
end STLC3
