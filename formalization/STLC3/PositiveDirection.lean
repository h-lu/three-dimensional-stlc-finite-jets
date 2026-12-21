/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveMass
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

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable {δ : ℝ}

lemma Running.range (h : B.Running s) (i : Fin n) : B.start i s ∈ Icc 0 (B.total s) := by
  have hd : 0 ≤ B.durations s := fun j => (h j).le
  refine ⟨tick_nonneg hd _,?_⟩
  rw [total,← tick_last]
  exact tick_mono hd i.isLt.le

lemma Running.monotone (h : B.Running s) : Monotone (fun i => B.start i s) := by
  intro i j h'
  exact tick_mono (t := B.durations s) (fun i => (h i).le) h'

def Directed [Fintype κ] (B : Portion κ n) (m : ℕ) (A : κ → ℝ) (D : ℝ → ℝ)
    (δ : ℝ) (i j : Fin n) :=
  ∀ᶠ s in tiny, Close (B.W m A D s 0) 0 δ 1 (B.start i s) (B.start j s)

theorem direction_count (m : ℕ) (hp : 0 < δ) (hs : δ ≤ 1/16) :
    ∃ q : ℕ, 0 < q ∧ ∀ {κ : Type} [Fintype κ] {n : ℕ} (B : Portion κ n)
      {A : κ → ℝ} {D : ℝ → ℝ}, B.Limits m A D → Hits univ q (B.Directed m A D δ) := by
  obtain ⟨q,hq,hu⟩ := differential_count (m+1) hp hs
  refine ⟨q,hq,?_⟩
  intro κ _ n B A D h W _
  let i := W.a 0
  obtain ⟨H⟩ := h.runs
  obtain ⟨C,hC⟩ := h.mass H i
  obtain ⟨η,hη,hR⟩ := hu 1 one_pos C
  have hb := (integral_error h i (Fintype.card (κ ⊕ Option κ))).eventually_lt_const hη
  apply finite_take (U := tiny) (P := fun s k =>
    Close (B.W m A D s 0) 0 δ 1 (B.start (W.a k) s) (B.start (W.b k) s))
  filter_upwards [hC,hb,h.differential H i,h.positive,along_pos.mp (h.duration i)]
    with s he hb hd ht hl
  have hh : B.Running s := ht
  let V : Series ℝ q := ⟨fun k => B.start (W.a k) s,fun k => B.start (W.b k) s,
    fun _ hk => hh.monotone (W.le _ hk),
    fun _ _ hj hk => hh.monotone (W.gap _ _ hj hk)⟩
  have hg := hR hl.le (fun _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl) hd he hb.le
  obtain ⟨k,hk,hw⟩ := hg V (fun _ _ => ⟨hh.range _,hh.range _⟩)
  exact ⟨k,hk,hw.1⟩

end Portion
end Transport
end STLC3
