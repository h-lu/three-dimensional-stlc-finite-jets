/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {f : Fin n → Domain → E} {i j : Fin n}
    {M : Value tiny} {u v : ℝ → ℝ}

variable {κ : Type} {Y : κ → Fin n → Domain → E}

omit [CompleteSpace E] in
lemma highest_family (h : ∀ r, Matched (Y r)) (a : Fin n) (e : κ) :
    ∃ r i, ∃ w ∈ Icc (0:ℝ) 1, ∀ t j z, z ∈ Icc (0:ℝ) 1 →
      mag tiny (fun s => Y t j (s,z)) ≲ₐ mag tiny (fun s => Y r i (s,w)) := by
  let _ : Nonempty (κ × Fin n × Icc (0:ℝ) 1) := ⟨e,a,0,left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨⟨r,i,w,hw⟩,he⟩ := highest (F := fun z : κ × Fin n × Icc (0:ℝ) 1 =>
    fun s => Y z.1 z.2.1 (s,z.2.2)) (fun z => strip_slice ((h _).analytic _ _ z.2.2.property))
  exact ⟨r,i,w,hw,fun t j z hz => he (t,j,⟨z,hz⟩)⟩

namespace Matched
variable (h : Matched f)
include h

/-- A flow with vanishing relative variation on each segment has
the same leading position throughout its finite word. -/
theorem relative (i : Fin n) (hi : mag tiny (fun s => f i (s,0)) ≠ 0)
    (hd : ∀ j w, w ∈ Icc (0:ℝ) 1 →
      mag tiny (fun s => fractionDr (f j) (s,w)) ≪ₐ mag tiny (fun s => f j (s,w)))
    (j : Fin n) (hu : Inside u) :
    mag tiny (fun s => f j (s,u s)-f i (s,0)) ≪ₐ mag tiny (fun s => f i (s,0)) := by
  obtain ⟨a,v,hv,hb⟩ := h.highest_at i
  have hg := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hs := (solid_mag (strip_slice (h.analytic i 0 hg)) hi).trans (hb i _ hg)
  have hd' := fun j w hw => (hd j w hw).trans (hb j w hw)
  exact (h.travel hs hd' j i hu (fixed_inside hg)).trans
    (mag_close (h.travel hs hd' a i (fixed_inside hv) (fixed_inside hg)))

end Matched
end Transport
end STLC3
