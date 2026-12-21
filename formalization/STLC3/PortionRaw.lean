/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionProfile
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

namespace Profile
variable (H : B.Profile m)
include H

variable {q : ℕ}

lemma cell_raw (r : κ) (i : Fin n) (hq : q ≤ 1) :
    ∀ᶠ s in tiny, Raw (fun j => chain B m r s (j+q)) (m+2-q)
      (H.α s) (force B s) H.constant (e B s) (B.start i s) (B.stop i s) := by
  filter_upwards [H.geometry.connected,H.geometry.positive,H.valid] with s hc hp hv
  change B.Running s at hp
  have he := ((hv i).column (B.start i s) r).raw q hq
  refine (he.raise (H.limit i)).patch ?_ ?_ (hp.opened_eq H.g i) (hp.opened_eq (fun j => (B.slot j).g) i)
  · intro j
    unfold chain capped
    split
    · exact hp.stitched_eq (hc.signal r (j+q)) i
    exact fun _ _ => rfl
  unfold chain capped
  rw [ite_eq_right (by omega)]

lemma raw (r : κ) (hq : q ≤ 1) (hxy : x ≤ y) :
    ∀ᶠ s in tiny, Raw (fun j => chain B m r s (j+q)) (m+2-q)
      (H.α s) (force B s) H.constant (e B s) (B.time x s) (B.time y s) := by
  refine pieces hxy (fun a b => ∀ᶠ s in tiny, Raw
    (fun j => chain B m r s (j+q)) (m+2-q)
      (H.α s) (force B s) H.constant (e B s) (B.time a s) (B.time b s)) ?_ ?_ ?_
  · intro a _ b _ hab he
    have hb := H.geometry.positive.stamp b
    rw [← he] at hb
    filter_upwards [H.cell_raw r a.slot hq,H.geometry.positive.stamp a,hb,
      along_le.mp (H.geometry.positive.mono hab)] with s hs ha hb ht
    exact hs.sub ha.1 ht hb.2
  · intro a _ b _ he
    filter_upwards [H.cell_raw r a.slot hq,H.geometry.positive.stamp a,
      along_eq.mp (B.jump_time he)] with s hs ha ht
    rw [← ht]
    exact hs.sub ha.1 le_rfl ha.2
  intro a b c _ _ ha hb
  exact (ha.and hb).mono fun _ he => he.1.join he.2

lemma first (r : κ) (hxy : x ≤ y) :
    ∀ᶠ s in tiny, Raw (chain B m r s) (m+2)
      (H.α s) (force B s) H.constant (e B s) (B.time x s) (B.time y s) :=
  H.raw r (q := 0) zero_le_one hxy

lemma second (r : κ) (hxy : x ≤ y) :
    ∀ᶠ s in tiny, Raw (fun j => chain B m r s (j+1)) (m+1)
      (H.α s) (force B s) H.constant (e B s) (B.time x s) (B.time y s) :=
  H.raw r (q := 1) le_rfl hxy

lemma integrable (hxy : x ≤ y) :
    ∀ᶠ s in tiny, IntervalIntegrable (H.α s) volume (B.time x s) (B.time y s) :=
  (H.first B.E hxy).mono fun _ hh => hh.alpha

end Profile
end Portion
end Transport
end STLC3
