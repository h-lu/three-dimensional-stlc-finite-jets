/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveRows
public import STLC3.MarkedCriterion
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


structure Limits (B : Portion κ n) (m : ℕ) (A : κ → ℝ) (D : ℝ → ℝ) : Prop where
  linked : B.Linked
  segments : ∀ i, (B.slot i).Positive B.Y B.d D (m+2)
  closure : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ s in tiny, ∀ i, (B.slot i).Closed B.Y B.d m L s
  short : B.T ≪ₐ 1
  width : B.T ≲ₐ along tiny B.σ
  coefficients : ∀ r, 0 < A r
  values : ∀ i, ∀ v ∈ Icc (0:ℝ) 1, B.speed i v - scalar tiny (A (B.l i)) ≪ₐ 1
  below : ∀ r, along tiny (B.d r) ≲ₐ along tiny D
  attained : ∃ r, along tiny D ≲ₐ along tiny (B.d r)

def payment (B : Portion κ n) (r : κ) (i : Fin n) :=
  (B.slot i).pay (B.Y r) (B.d r)

lemma Connected.payment (h : B.Connected s) (r : κ) : Meets (B.payment r) s := by
  intro i j he
  change ((B.slot i).point (s,1)).p (Transport.units (B.L s) (B.d r s) (B.Y r)
    (B.state i (s,1))) = ((B.slot j).point (s,0)).p
    (Transport.units (B.L s) (B.d r s) (B.Y r) (B.state j (s,0)))
  rw [(h i j he).1,(h i j he).2]

def ε (B : Portion κ n) (s : ℝ) := √(B.total s)
def θ (B : Portion κ n) (s : ℝ) := √(B.ε s)
def β (B : Portion κ n) (s : ℝ) := B.θ s / B.total s
def ζ (B : Portion κ n) (D : ℝ → ℝ) (s : ℝ) := B.ξ s * D s
def Z (B : Portion κ n) (s : ℝ) (r : κ) (k : ℕ) :=
  B.stitched (B.signal r k) s
def P (B : Portion κ n) (s : ℝ) (r : κ) := B.stitched (B.payment r) s
def rows (B : Portion κ n) (m : ℕ) (A : κ → ℝ) (D : ℝ → ℝ) :=
  weighted m A B.Z B.P (B.ζ D) B.ε
def W [Fintype κ] (B : Portion κ n) (m : ℕ) (A : κ → ℝ) (D : ℝ → ℝ) (s : ℝ) :=
  vector (B.rows m A D s)

namespace Limits
variable (h : B.Limits m A D)
include h

lemma positive : B.positive :=
  eventually_all.mpr fun i => (h.segments i).time.filter_mono tiny_le

lemma connected : ∀ᶠ s in tiny, B.Connected s := by
  apply Eventually.filter_mono tiny_le
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases he : i.val+1=j.val
  · filter_upwards [right_open (h.linked i j he),
      (h.segments i).all,(h.segments j).all] with s hs hi hj _
    exact point_eq (hi _ (right_mem_Icc.mpr zero_le_one))
      (hj _ (left_mem_Icc.mpr zero_le_one)) hs
  exact Eventually.of_forall fun _ hh => (he hh).elim

lemma status (i : Fin n) (hv : v ∈ Icc (0:ℝ) 1) :
    (B.slot i).Unmarked (fun _ => v) (along tiny D) :=
  (h.segments i).bounds _ (one.const _) (Eventually.of_forall fun _ => hv)

lemma edge (he : i.val+1 = j.val) : B.Edge i j := by
  have hu := h.status i (right_mem_Icc.mpr zero_le_one)
  have hv := h.status j (left_mem_Icc.mpr zero_le_one)
  exact ⟨he,h.connected.mono fun _ hs => (hs _ _ he).2,hu.well,hu.moving,hv.moving,
    hu.letter.first,hv.letter.first,hu.letter.second,hv.letter.second,hu.weight⟩

lemma fast (i : Fin n) (hv : v ∈ Icc (0:ℝ) 1) : 1 ≲ₐ B.speed i v := by
  have hh := scalar_unit tiny (h.coefficients (B.l i))
  exact hh.trans ((h.values i v hv).trans hh).close.2

lemma duration (i : Fin n) : 0 < B.T := by
  by_contra! he
  have hz := h.positive.term i
  rw [he.antisymm h.positive.total_nn] at hz
  exact (h.positive.duration i).ne' hz.zero

lemma runs [Finite κ] :
    Nonempty (∀ i, (B.slot i).PositiveRun B.Y B.d D m (B.start i)) := by
  obtain ⟨L,hl,hc⟩ := h.closure
  choose C M R g he using fun i => (h.segments i).valid hl (hc.mono fun _ hs => hs i)
  exact ⟨fun i => ⟨B.l i,B.E,rfl,rfl,rfl,rfl,C i,L,M i,R i,g i,he i⟩⟩

end Limits
end Portion
end Transport
end STLC3
