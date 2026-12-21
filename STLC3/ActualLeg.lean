/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorLeg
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


def leg (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) : Leg := ⟨f.record C j,F⟩
abbrev spot (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) := (f.leg C j).spot

namespace Record
variable (C : Lens V)

lemma point (f : Family B D F i X univ K) (j : Fin n) (ρ s : ℝ) :
    (f.spot C j ρ).q s = C.read ((f.segment j).q (s,ρ)) := loc f C j _

lemma budget (hj : f.Live j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).budget = along tiny (fun s => (f.segment j).pairing s (s,ρ)) :=
  (Sheet.pairing_arc (state f C j ρ) F).symm.trans (along_eq.mpr (pairing C hj hρ))

lemma spin (f : Family B D F i X univ K) (j : Fin n) (ρ : ℝ) :
    (f.spot C j ρ).spin (C.vector (i j)) = f.rotation C j ρ := by
  apply along_eq.mpr
  filter_upwards [(Sheet.fixed_limit ρ).eventually (state f C j ρ).eventually_analyticAt] with s hs
  exact (Sheet.spin_eq (F := F) hs (C.field (i j)) (Y := C.vector (i j)) rfl).symm

lemma paid (hj : f.Live j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).pay (C.vector (i j)) = -f.slotCharge j := by
  rw [← payment C hj hρ]
  apply along_eq.mpr
  filter_upwards with s
  exact (Sheet.pay3 F ((f.record C j).p (s,ρ))
    (C.vector (i j) ((f.record C j).loc F (s,ρ)))).symm

lemma time_eq (f : Family B D F i X univ K) (j : Fin n) :
    (f.leg C j).time = f.span j := along_eq.mpr (Eventually.of_forall (time f C j))

lemma links (h : j < j') (hg : ∀ y, j < y → y < j' → ¬f.Live y) :
    (f.leg C j).Links (f.leg C j') := by
  have hh := (f.common_endpoint _ h hg).filter_mono tiny_le
  constructor
  · filter_upwards [hh] with s hs
    change (f.spot C j 1).q s = (f.spot C j' 0).q s
    rw [point,point,hs.1]
  filter_upwards [hh] with s hs
  change (f.record C j).mom F (s,1) = (f.record C j').mom F (s,0)
  simp only [Sheet.mom,record,Sheet.convertSheet,hs.1,hs.2]

end Record
end Hierarchy.Family

end STLC3
