/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseRepeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation
variable {x y z : Value tiny} {a b : ℝ}

lemma Slack.scalar_le_of (h : Slack (scalar tiny a*x) (scalar tiny b*x) x) (hx : 0 < x) :
    a ≤ b := by
  by_contra! he
  have hh := sub_pos.mpr he
  obtain ⟨e,hu,hv⟩ := h
  have ht : 0 < scalar tiny (a-b)*x := mul_pos (scalar_pos.mpr hh) hx
  have hr : scalar tiny (a-b)*x ≤ e := by
    change (scalar tiny a-scalar tiny b)*x ≤ e
    rw [sub_mul]
    linarith
  exact hu.not_ge hx.ne' ((scalar_factor hh.ne' _).2.trans (below ht.le hr))

lemma Slack.scalar_sign (h : Slack (scalar tiny a*x) 0 x) (hx : 0 < x) : a ≤ 0 :=
  Slack.scalar_le_of (b := 0) (by rwa [show scalar tiny 0 = 0 from rfl,zero_mul]) hx

lemma Slack.sign_scalar (h : Slack 0 (scalar tiny a*x) x) (hx : 0 < x) : 0 ≤ a :=
  Slack.scalar_le_of (a := 0) (by rwa [show scalar tiny 0 = 0 from rfl,zero_mul]) hx

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Spot.Mapped
variable {e : FastLabel F X} {Q : Pattern (C.pivot e)} (h : S.Mapped D P e Q)
include h

lemma increasing (hp : P.key ≠ 0) (hi : (i,false) ∈ P.roles) (hj : (j,false) ∈ P.roles)
    (he : P.B i < P.B j) : Q.B i < Q.B j := by
  by_contra! hh
  have hu : scalar tiny (Q.B j)*Q.G D ≤ scalar tiny (Q.B i)*Q.G D :=
    mul_le_mul_of_nonneg_right (scalar_le.mpr hh) (Q.nn h.basic)
  have ht : Slack (scalar tiny (P.B j)*P.G S) (scalar tiny (P.B i)*P.G S) (P.G S) :=
    (Slack.of_le hu _).adjust (h.leading hj) (h.leading hi)
  exact he.not_ge (ht.scalar_le_of (P.positive hp h.toBasic))

lemma new_split (hi : (i,false) ∈ P.roles) (he : C.l₀ i S ≪ₐ S.x) :
    (C.pivot e).l₀ i D ≪ₐ D.x := ((h.duration hi).upper.faint he).trans h.size_x.2

lemma new_costly (hi : (i,false) ∈ P.roles) (he : S.x ≪ₐ C.l₀ i S) :
    D.x ≪ₐ (C.pivot e).l₀ i D := (h.size_x.1.faint he).trans (h.duration hi).lower

end Spot.Mapped
end FastSector

end STLC3
