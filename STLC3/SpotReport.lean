/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PatternFormulas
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

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}

variable {P : Pattern C}


structure Pattern.Valid (P : Pattern C) : Prop where
  ready : AxisChoice.Ready F X
  flip : C.flip = V.sy
  ref : (V.ref.val,true) ∈ P.roles
  carrier : (C.carrier,false) ∈ P.roles
  radial : ∀ i, (i,true) ∈ P.roles → 0 < C.ε * C.U i
  vertical : ∀ i, (i,false) ∈ P.roles → 0 < -C.ε * C.side i (V.height i)

lemma Pattern.Valid.speed (h : P.Valid) (hd : d ∈ P.roles) : C.speed d ≠ 0 := by
  rcases d with ⟨i,_|_⟩
  · exact abs_ne_zero.mpr (mul_ne_zero_iff.mp (h.vertical _ hd).ne').2
  exact abs_ne_zero.mpr (mul_ne_zero_iff.mp (h.radial _ hd).ne').2

structure Spot.Report (S : Spot) (P : Pattern C) : Prop extends S.Basic where
  lead : P.Leads S.x S.y
  entry : ∀ d, Pattern.Entry (C := C) S d
  role : ∀ d ∈ P.roles, S.Role V d

namespace Spot.Report
variable (h : S.Report P)
include h

lemma regular (i : Label m) : S.Regular (C.G i) :=
  (h.entry (i,true)).regular h.toBasic

lemma horizontal (hi : (i,true) ∈ P.roles) : S.Radial V i := h.role _ hi
lemma lateral (hi : (i,false) ∈ P.roles) : S.Lateral V i := h.role _ hi

lemma bound (hv : P.Valid) : P.G S ≲ₐ S.y := P.limit h.toBasic hv.ready h.role

lemma scaled (hd : d ∈ P.roles) : P.Scaled S d (C.G d.1) (P.main d) :=
  P.scaled h.toBasic h.lead hd (h.entry _)

lemma unit (hv : P.Valid) (hd : d ∈ P.roles) : C.unit d S ≪ₐ 1 :=
  (h.role _ hd).unit h.toBasic C (hv.speed hd)

lemma weight (hv : P.Valid) (hd : d ∈ P.roles) : 0 < C.unit d S :=
  C.positive (hv.speed hd) h.toBasic

end Spot.Report

lemma Spot.Lateral.leg {D : Leg} (hh : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).Lateral V i) :
    D.VClass V i (V.height i) :=
  ⟨(hh 0 (left_mem_Icc.mpr zero_le_one)).1,fun _ hu => (hh _ hu).2⟩
lemma Spot.Radial.leg {D : Leg} (hh : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).Radial V i) :
    D.HClass V i := ⟨(hh 0 (left_mem_Icc.mpr zero_le_one)).1,fun _ hu => (hh _ hu).2⟩
lemma Spot.Passive.leg {D : Leg} (hh : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).Passive V i) :
    D.SClass V i := ⟨(hh 0 (left_mem_Icc.mpr zero_le_one)).1,fun _ hu => (hh _ hu).2⟩

end FastSector

end STLC3
