/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialZero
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


lemma slot_spread (f : Family B D F i X univ K) (he : j < j') :
    scalar tiny K * f.slotCharge j < f.slotCharge j' := by
  apply along_lt.mpr
  apply Eventually.filter_mono tiny_le
  filter_upwards [(Param.vertical f.theta).eventually f.local_conditions,self_mem_nhdsWithin]
    with s hs hs'
  have h := hs hs'
  have hu := mul_lt_mul_of_pos_left (h.2.1.2 j j' he) h.2.2.2.2.2.price.1
  rw [mul_left_comm] at hu
  exact hu

lemma slot_mono (f : Family B D F i X univ K) : StrictMono f.slotCharge :=
  fun _ _ he => along_lt.mpr ((f.toll_strict.filter_mono tiny_le).mono fun _ hs => hs he)

end Hierarchy.Family

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


namespace Lens
variable {K c : ℝ} {d e : Label m × Bool}

def Room (C : Lens V) (K c : ℝ) :=
  ∀ d e, C.speed d ≠ 0 → c*C.speed e < K*C.speed d

lemma room (C : Lens V) (c : ℝ) : ∀ᶠ K in atTop, C.Room K c := by
  apply eventually_all.mpr
  intro d
  apply eventually_all.mpr
  intro e
  filter_upwards [eventually_gt_atTop (c*C.speed e/C.speed d)] with K hk hd
  exact (div_lt_iff₀ (lt_of_le_of_ne (C.speed_nn _) hd.symm)).mp hk

lemma Room.mono (hk : C.Room K c) {t : ℝ} (ht : t ≤ c) : C.Room K t :=
  fun d e hd => (mul_le_mul_of_nonneg_right ht (C.speed_nn e)).trans_lt (hk d e hd)

lemma speed_pos (hd : C.speed d ≠ 0) : 0 < scalar tiny (C.speed d) :=
  scalar_pos.mpr (lt_of_le_of_ne (C.speed_nn _) hd.symm)

lemma Room.compare (hk : C.Room K c) (hd : C.speed d ≠ 0) (he : C.speed e ≠ 0)
    (ht : 0 < T) (hg : scalar tiny K*T < M) :
    scalar tiny c*(T/scalar tiny (C.speed d)) < M/scalar tiny (C.speed e) := by
  have h₁ := speed_pos hd
  have h₂ := speed_pos he
  have hh : scalar tiny c*scalar tiny (C.speed e) < scalar tiny K*scalar tiny (C.speed d) :=
    along_lt.mpr (Eventually.of_forall fun _ => hk _ _ hd)
  rw [← mul_div_assoc,div_lt_div_iff₀ h₁ h₂,mul_right_comm]
  exact (mul_lt_mul_of_pos_right hh ht).trans (by rw [mul_right_comm]; exact mul_lt_mul_of_pos_right hg h₁)

end Lens
end FastSector

end STLC3
