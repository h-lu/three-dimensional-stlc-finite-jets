/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensSheet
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
open MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ}
namespace Record
variable (C : Lens V)

lemma payment (hj : f.Live j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    along tiny (fun s => (f.record C j).payment (C.field (i j)) (s,ρ)) =
      -f.slotCharge j := by
  have ht := limit f j ρ
  unfold slotCharge
  rw [← along_neg,along_eq]
  filter_upwards [ht.eventually C.coordinates.near,
    ht.eventually (C.relates (i j)).eq.eventually_nhds,
    (f.segment_price j hj).filter_mono tiny_le] with s hc hr hp
  have he : Relates C.χ ((f.segment j).q (s,ρ)) (X.vertex (i j)) (C.field (i j)) :=
    ⟨hc.toChart,hr⟩
  simp only [record,Sheet.payment,Sheet.convertSheet,one_smul,hc.pair he]
  exact hp ρ hρ

lemma pairing (hj : f.Live j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    ∀ᶠ s in tiny, (f.record C j).pairing s (s,ρ) = (f.segment j).pairing s (s,ρ) := by
  filter_upwards [(limit f j ρ).eventually C.coordinates.near,
    (f.segment_solves j hj).filter_mono tiny_le] with s hc hs
  exact (Sheet.pair_tangent (c := 1) (d := 1) hc (hs ρ hρ).state s).trans (one_mul _)

lemma small (A : f.Scene b α μ R k) (hj : f.Live j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    along tiny (fun s => (f.record C j).pairing s (s,ρ)) ≪ₐ f.slotCharge j := by
  apply Scale.faint_iff.mpr
  intro n
  have hp : 0 < (n:ℝ)+1 := by positivity
  filter_upwards [pairing C hj hρ,
    (f.charge_small j A.actual hj (inv_pos.mpr hp)).filter_mono tiny_le,
    f.toll_pos.filter_mono tiny_le] with s he hs ht
  rw [he,abs_of_pos (ht.1 _)]
  apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
  exact (le_inv_mul_iff₀ hp).mp (hs _ hρ)

end Record
end Hierarchy.Family

end STLC3
