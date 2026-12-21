/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositivePortion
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

variable (H : ∀ i, (B.slot i).PositiveRun B.Y B.d D m (B.start i))


def shift := B.opened (fun i => (H i).g)

lemma rows_meet (hs : B.Running s) (hh : B.Connected s) (i : Fin n)
    (r : κ ⊕ Option κ) (k : ℕ) :
    EqOn ((H i).rows A B.ε s r k) (B.rows m A D s r k) (B.cell i s) :=
  fun _ ht => weighted_congr
    (Z := (H i).Z) (Z' := B.Z) (P := (H i).P) (P' := B.P)
    (fun a b => hs.stitched_eq (hh.signal a b) i ht)
    (fun a => hs.stitched_eq (hh.payment a) i ht) r k

lemma join_rows (i : Fin n)
    (hw : ∀ j, Rows (B.rows m A D s) (m+2) (shift H s) (B.β s)
      (B.start j s) (B.stop j s)) :
    Rows (B.rows m A D s) (m+2) (shift H s) (B.β s) 0 (B.total s) := by
  have hp (j : ℕ) (hj : j < n) :
      Rows (B.rows m A D s) (m+2) (shift H s) (B.β s) 0 (tick (B.durations s) (j+1)) := by
    induction j with
    | zero =>
      let x : Fin n := ⟨0,hj⟩
      have he := hw x
      rw [B.stop_eq,start,show x.val = 0 from rfl,tick_zero] at he
      exact he
    | succ j ih =>
      let x : Fin n := ⟨j+1,hj⟩
      have he := hw x
      rw [B.stop_eq] at he
      exact (ih (by omega)).join he
  have hn : 0 < n := Nat.pos_of_ne_zero (by have hi := i.isLt; omega)
  have he := hp (n-1) (by omega)
  rw [Nat.sub_add_cancel hn,tick_last] at he
  exact he

namespace Limits
variable (h : B.Limits m A D)
include h

lemma root (i : Fin n) :
    0 < along tiny B.ε ∧ along tiny B.ε ≪ₐ 1 ∧ along tiny B.ε * along tiny B.ε = B.T :=
  root_time (h.duration i) h.short

lemma fourth (i : Fin n) :
    0 < along tiny B.θ ∧ along tiny B.θ ≪ₐ 1 ∧ along tiny B.ε ≪ₐ along tiny B.θ := by
  obtain ⟨hp,hs,he⟩ := root_time (h.root i).1 (h.root i).2.1
  refine ⟨hp,hs,?_⟩
  change along tiny B.θ * along tiny B.θ = _ at he
  rw [← he]
  exact hs.bounded _

lemma cells [Finite κ] (i : Fin n) :
    ∀ᶠ s in tiny, Rows (B.rows m A D s) (m+2) (shift H s) (B.β s)
      (B.start i s) (B.stop i s) := by
  obtain ⟨he,hf,ht⟩ := h.root i
  obtain ⟨hh,_,hw⟩ := h.fourth i
  have hr := (H i).estimates h.coefficients (h.duration i) he hf.weak hh hw ht h.width
  filter_upwards [h.positive,h.connected,hr] with s hs hb hu
  exact hu.patch (rows_meet H hs hb i)
    (fun _ => weighted_stop ..) (Running.opened_eq hs (fun j => (H j).g) i)

lemma rows [Finite κ] (i : Fin n) :
    ∀ᶠ s in tiny, Rows (B.rows m A D s) (m+2) (shift H s) (B.β s) 0 (B.total s) :=
  (eventually_all.mpr (h.cells H)).mono fun _ hs => join_rows H i hs

end Limits
end Portion
end Transport
end STLC3
