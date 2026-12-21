/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AdjustedCount
public import STLC3.PortionRaw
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

def mass (x y : Place n (Value tiny)) :=
  along tiny (fun s => ∫ t in B.time x s..B.time y s, H.α s t) * along tiny B.σ

def tape : Tape (Place n (Value tiny)) κ (Value tiny) where
  l := B.label
  E := B.E
  marked := B.marked
  T := B.T
  σ := along tiny B.σ
  ξ := along tiny B.ξ
  a r := Place.get (B.coeff r)
  A := H.mass
  S := Place.get (fun i => (B.slot i).S)
  P := Place.get B.price
  Z r := Place.get (B.signal r 0)
  Y r := Place.get (B.signal r 1)

def ribbon : Tape.Ribbon H.tape m where
  τ := B.time
  α := H.α
  g := force B
  C := fun _ => H.constant
  e := e B
  Z := chain B m
  mono := H.geometry.positive.mono
  full _ _ := H.geometry.positive.full
  span _ _ := H.geometry.positive.span
  coef := scalar_size _ _
  pay := rfl
  mass _ _ _ := rfl
  load := H.load
  first j _ _ := H.first j
  next j _ _ := H.second j
  base j := H.level j 0 (by omega)
  second j := H.level j 1 (by omega)

lemma unit (i : Fin n) : 0 < H.tape.σ := (H.geometry.checked i).start.core.lower
lemma upper (i : Fin n) : H.tape.σ ≤ 1 := (H.geometry.checked i).start.core.upper
lemma fee (i : Fin n) : 0 < H.tape.ξ := (H.geometry.checked i).start.core.pos

lemma nonnegative (hxy : x ≤ y) : 0 ≤ H.mass x y := by
  refine mul_nonneg (along_nn.mpr ?_) (H.unit x.slot).le
  filter_upwards [H.first B.E hxy] with s he
  exact intervalIntegral.integral_nonneg_of_ae_restrict he.le he.an

lemma joint (hx : x ≤ y) (hy : y ≤ z) : H.mass x z = H.mass x y + H.mass y z := by
  rw [mass,mass,mass,← add_mul]
  congr 1
  apply along_eq.mpr
  filter_upwards [H.integrable hx,H.integrable hy] with s ha hb
  exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm

lemma mono {w : Place n (Value tiny)} (hw : w ≤ x) (hx : x ≤ y) (hy : y ≤ z) :
    H.mass x y ≤ H.mass w z := by
  rw [H.joint hw (hx.trans hy),H.joint hx hy]
  exact (le_add_of_nonneg_right (H.nonnegative hy)).trans
    (le_add_of_nonneg_left (H.nonnegative hw))

lemma change (h : Jump x y) : H.mass x y = 0 := by
  have hz : along tiny (fun s => ∫ t in B.time x s..B.time y s, H.α s t) = 0 := by
    apply along_eq.mpr
    filter_upwards [along_eq.mp (B.jump_time h)] with s hs
    rw [hs,intervalIntegral.integral_same]
  rw [mass,hz,zero_mul]

lemma mass_eq (he : x.slot = y.slot) :
    H.mass x y = (B.slot x.slot).mass (B.start x.slot) H.α x.frac y.frac := by
  unfold mass Slot.mass time
  rw [← he]
  rfl

lemma mass_bounds (hxy : x ≤ y) (he : x.slot = y.slot) :
    (B.atTime y-B.atTime x)*H.tape.speed x ≲ₐ H.mass x y ∧
    H.mass x y ≲ₐ (B.atTime y-B.atTime x)*H.tape.speed x := by
  rw [B.time_diff he,H.mass_eq he]
  exact (H.geometry.checked x.slot).mass (H.geometry.length _)
    (H.valid.mono fun _ hh => hh x.slot)
    (Eventually.mono H.geometry.positive fun _ hh => Running.opened_eq hh H.g x.slot)
    (Place.range hxy he)

end Profile
end Portion
end Transport
end STLC3
