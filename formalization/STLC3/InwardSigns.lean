/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

lemma entry_small (hl : M*C.l₀ j S ≪ₐ R) :
    S.entryTerm P j M - S.torque P j ≪ₐ R := by
  rw [entryTerm,add_sub_cancel_left]
  exact Faint.unit_mul ((S.ax_size _).sub (scalar_size _ _)) hl

lemma slope_small (hl : M*C.l₀ j S ≪ₐ R) : S.slopeCost C j M ≪ₐ R :=
  Faint.unit_mul ((scalar_size _ _).add (S.ax_size _)) hl

lemma entry_force (h : S.Report P) (hv : P.Valid) (hi : (i,true) ∈ P.roles)
    (ht : 0 < T) (ho : 0 < priceOrder T) (hr : T*C.d₀ i S ≍ₐ R)
    (hl : M*C.l₀ j S ≪ₐ R)
    (he : Slack (S.radialCost C i T) (S.entryTerm P j M) R) :
    0 < (P.a:ℝ)*P.B j ∧ R ≲ₐ P.G S := by
  have hf := he.trans (Slack.of_error (entry_small hl))
  have hp := radial_pos h hv hi ht ho
  have hb := hr.2.trans (radial_size h.toBasic ho C i).2
  have hn : 0 < S.torque P j := by
    by_contra! hh
    have hu := hf.trans (Slack.of_le hh _)
    exact unit_of_ne hp.ne' ((hu.small hp.le (no_cost _) (same _)).trans hb)
  refine ⟨scalar_pos.mp (pos_of_mul_pos_left hn (P.nn h.toBasic)),?_⟩
  obtain ⟨e,he,hg⟩ := hf
  exact ((hb.trans (below hp.le hg)).absorb he).trans (torque_bound (same _) _)

lemma exit_force (h : S.Report P) (hv : P.Valid) (hi : (i,true) ∈ P.roles)
    (ht : 0 < T) (ho : 0 < priceOrder T) (hr : T*C.d₀ i S ≍ₐ R)
    (hl : M*C.l₀ j S ≪ₐ R)
    (he : Slack (S.torque P j + S.radialCost C i T) (S.slopeCost C j M) R) :
    (P.a:ℝ)*P.B j < 0 := by
  by_contra! hh
  have ht' : 0 ≤ S.torque P j := mul_nonneg (scalar_le.mpr hh) (P.nn h.toBasic)
  have hp := radial_pos h hv hi ht ho
  have hb := hr.2.trans (radial_size h.toBasic ho C i).2
  rw [add_comm] at he
  exact unit_of_ne hp.ne' (((he.drop ht').small hp.le (slope_small hl) (same _)).trans hb)

end Spot
end FastSector

end STLC3
