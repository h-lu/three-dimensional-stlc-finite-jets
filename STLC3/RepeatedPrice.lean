/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveTravel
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

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)

open IntervalChain IntervalChain.Place

def multiplier (x : Fin N) := f.coeff (H.idx x) * f.theta (H.idx x)

lemma toll (x : Fin N) :
    along tiny (fun s => f.toll s (H.idx x)) =
      along tiny (f.common r)*scalar tiny (H.multiplier x) :=
  toll_scale (H.group x)

lemma strict_multipliers : StrictMono H.multiplier := by
  intro x y h
  have hl : along tiny (fun s => f.toll s (H.idx x)) < along tiny (fun s => f.toll s (H.idx y)) :=
    along_lt.mpr ((f.toll_strict.filter_mono tiny_le).mono fun _ hs => hs (H.order h))
  rw [H.toll,H.toll] at hl
  exact lt_of_not_ge fun he => hl.not_ge (mul_le_mul_of_nonneg_left (scalar_le.mpr he)
    (along_pos.mpr ((f.common_pos r).filter_mono tiny_le)).le)

lemma pay_eq (x : Fin N) :
    G.priceAt (G.l x) (leave x) =
      -(along tiny G.ξ*along tiny (G.d (G.l x))*scalar tiny (H.multiplier x)) := by
  have he : G.priceAt (G.l x) (leave x) = along tiny (fun s => G.payment (G.l x) x (s,1)) :=
    Place.read _ rfl rfl
  have hp : along tiny (fun s => G.payment (G.l x) x (s,1)) =
      along tiny G.c * along tiny (G.d (G.l x)) *
        (-along tiny (fun s => f.toll s (H.idx x))) := by
    rw [← along_neg,← along_mul,← along_mul,along_eq]
    have ht := (H.left x).q_limit.mono_left tiny_le
    filter_upwards [ht.eventually H.coordinates.near,ht.eventually (H.chart x).eq,
      (f.price_end _ (H.live x)).filter_mono tiny_le] with s hc hh hs
    change ((G.A x).linear (G.L s) (G.d (G.l x) s) (G.c s)).payment
      (Transport.units (G.L s) (G.d (G.l x) s) (G.Y (G.l x))) (s,1) = _
    rw [Sheet.linear_payment,H.state,← hs]
    simp only [Sheet.convertSheet,Sheet.payment,one_smul,f.last_state,
      ContinuousLinearMap.comp_apply]
    unfold left at hh hc
    rw [← hh,hc.cancel]
  rw [he,hp,H.price,H.toll]
  ring

include H in
lemma repeated (hxy : x < y) (hx : G.l x = G.l y)
    (hd : along tiny D₀ ≲ₐ along tiny (G.d (G.l x))) :
    G.fare D₀ ≲ₐ G.priceAt (G.l x) (leave y) - G.priceAt (G.l x) (leave x) := by
  have he := scalar_unit tiny (sub_pos.mpr (H.strict_multipliers hxy))
  have hh := (hd.mul_left (along tiny G.ξ)).mul he
  rw [mul_one] at hh
  have hp := H.pay_eq y
  rw [← hx] at hp
  rw [hp,H.pay_eq]
  apply Dominated.trans hh
  rw [show scalar tiny (H.multiplier y-H.multiplier x) =
      scalar tiny (H.multiplier y) - scalar tiny (H.multiplier x) from rfl,
    mul_sub,neg_sub_neg]
  exact Dominated.neg_right.mp (by rw [neg_sub])

end Drawn
end Hierarchy.Family
end STLC3
