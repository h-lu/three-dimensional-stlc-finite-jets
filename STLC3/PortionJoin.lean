/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportPortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {f : Fin n → Domain → ℝ}

def cell (B : Portion κ n) (j : Fin n) (s : ℝ) := Icc (B.start j s) (B.stop j s)
def middle (B : Portion κ n) (j : Fin n) (s : ℝ) := Ioo (B.start j s) (B.stop j s)
def Running (B : Portion κ n) (s : ℝ) := ∀ j, 0 < B.durations s j
def Meets (f : Fin n → Domain → ℝ) (s : ℝ) :=
  ∀ i j : Fin n, i.val+1 = j.val → f i (s,1) = f j (s,0)

def onSlot (B : Portion κ n) (f : Fin n → Domain → ℝ) (j : Fin n) (s : ℝ) :=
  (B.slot j).pull s (B.start j s) (f j)

open Classical in
def stitched (B : Portion κ n) (f : Fin n → Domain → ℝ) (s t : ℝ) :=
  if h : ∃ j, t ∈ B.cell j s then B.onSlot f h.choose s t else 0

open Classical in
def opened (B : Portion κ n) (f : Fin n → Domain → ℝ) (s t : ℝ) :=
  if h : ∃ j, t ∈ B.middle j s then B.onSlot f h.choose s t else 0

namespace Running
variable (h : B.Running s)
include h

lemma duration (j : Fin n) : 0 < (B.slot j).span s := h j

lemma span (j : Fin n) : B.start j s < B.stop j s :=
  lt_add_of_pos_right _ (h.duration j)

lemma order (hij : i < j) : B.stop i s ≤ B.start j s := by
  rw [B.stop_eq]
  exact tick_mono (fun k => (h k).le) hij

lemma adjacent (hij : i < j) (he : B.start j s = B.stop i s) : i.val+1 = j.val := by
  by_contra hn
  let k : Fin n := ⟨i.val+1,by omega⟩
  have hk : i.val+1 = k.val := rfl
  have hkj : k < j := by omega
  have ht : B.stop i s = B.start k s := congrFun (B.continuous_time hk) _
  exact ((h.span k).trans_le (h.order hkj)).ne (ht.symm.trans he.symm)

lemma contact (hij : i < j) (hi : t ∈ B.cell i s) (hj : t ∈ B.cell j s) :
    i.val+1 = j.val ∧ t = B.stop i s ∧ t = B.start j s := by
  have he := h.order hij
  exact ⟨h.adjacent hij (le_antisymm (hj.1.trans hi.2) he),
    le_antisymm hi.2 (he.trans hj.1),le_antisymm (hi.2.trans he) hj.1⟩

lemma unique (hi : t ∈ B.middle i s) (hj : t ∈ B.cell j s) : i = j := by
  rcases lt_trichotomy i j with hh|hh|hh
  · exact (hi.2.not_ge ((h.order hh).trans hj.1)).elim
  · exact hh
  exact (hi.1.not_ge (hj.2.trans (h.order hh))).elim

lemma left (f : Fin n → Domain → ℝ) (i : Fin n) :
    B.onSlot f i s (B.start i s) = f i (s,0) :=
  by simpa only [instant_zero,onSlot] using (B.slot i).pulled s (B.start i s) (h i) 0 (f i)

lemma right (f : Fin n → Domain → ℝ) (i : Fin n) :
    B.onSlot f i s (B.stop i s) = f i (s,1) :=
  by simpa only [instant_one,stop,onSlot] using (B.slot i).pulled s (B.start i s) (h i) 1 (f i)

lemma equal (hf : Meets f s) (hi : t ∈ B.cell i s) (hj : t ∈ B.cell j s) :
    B.onSlot f i s t = B.onSlot f j s t := by
  have step (u v : Fin n) (hu : t ∈ B.cell u s) (hv : t ∈ B.cell v s) (huv : u < v) :
      B.onSlot f u s t = B.onSlot f v s t := by
    obtain ⟨he,ht,ht'⟩ := h.contact huv hu hv
    calc
      _ = f u (s,1) := ht.symm ▸ h.right f u
      _ = f v (s,0) := hf u v he
      _ = _ := ht'.symm ▸ (h.left f v).symm
  rcases lt_trichotomy i j with he|rfl|he
  · exact step _ _ hi hj he
  · rfl
  exact (step _ _ hj hi he).symm

lemma stitched_eq (hf : Meets f s) (i : Fin n) :
    EqOn (B.onSlot f i s) (B.stitched f s) (B.cell i s) := by
  intro t ht
  have he : ∃ j, t ∈ B.cell j s := ⟨i,ht⟩
  rw [stitched,dite_eq_left he]
  exact h.equal hf ht he.choose_spec

lemma opened_eq (f : Fin n → Domain → ℝ) (i : Fin n) :
    EqOn (B.onSlot f i s) (B.opened f s) (B.middle i s) := by
  intro t ht
  have he : ∃ j, t ∈ B.middle j s := ⟨i,ht⟩
  rw [opened,dite_eq_left he,h.unique ht (Ioo_subset_Icc_self he.choose_spec)]

lemma opened_cases (f : Fin n → Domain → ℝ) (ht : t ∈ B.cell i s) :
    B.opened f s t = 0 ∨ B.opened f s t = B.onSlot f i s t := by
  unfold opened
  split
  next he => exact Or.inr (by rw [h.unique he.choose_spec ht])
  exact Or.inl rfl

end Running
end Portion
end Transport
end STLC3
