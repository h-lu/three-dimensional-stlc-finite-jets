/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentFraction
public import STLC3.WordClock
public import STLC3.SlotMass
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

/-- A finite portion of a price group in one chart, with common
units for every occurrence of the same letter. -/
structure Portion (κ : Type) (n : ℕ) where
  A : Fin n → Sheet
  l : Fin n → κ
  E : κ
  marked : Set κ
  Y : κ → Field
  F : Frame
  L : ℝ → BasisMap
  d : κ → ℝ → ℝ
  c : ℝ → ℝ
  w : ℝ → ℝ
  σ : ℝ → ℝ
  ξ : ℝ → ℝ

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

section Read
variable (B : Portion κ n)

def slot (j : Fin n) : Slot :=
  ⟨B.A j,B.F,B.Y B.E,B.Y (B.l j),B.L,B.d (B.l j),B.d B.E,B.c,B.w,B.σ,B.ξ⟩

def label (x : Place n (Value tiny)) := B.l x.slot
def durations (s : ℝ) : Times n := fun j => (B.slot j).span s
def start (j : Fin n) (s : ℝ) := tick (B.durations s) j.val
def stop (j : Fin n) (s : ℝ) := B.start j s + (B.slot j).span s
def total (s : ℝ) := ∑ j, B.durations s j
def T := along tiny B.total
def time (x : Place n (Value tiny)) := (B.slot x.slot).clock (B.start x.slot) x.frac
def atTime (x : Place n (Value tiny)) := along tiny (B.time x)

def positive := ∀ᶠ s in tiny, ∀ j, 0 < B.durations s j

lemma time_eq (x : Place n (Value tiny)) :
    B.atTime x = along tiny (B.start x.slot)+along tiny (B.slot x.slot).span*x.pos := by
  unfold atTime time Slot.clock instant
  rw [along_add,along_mul,along_frac]

lemma stop_eq (i : Fin n) (s : ℝ) : B.stop i s = tick (B.durations s) (i.val+1) :=
  (tick_next _ _).symm

lemma continuous_time (h : i.val+1 = j.val) : B.stop i = B.start j := by
  funext s
  rw [B.stop_eq,h]
  rfl

lemma jump_time (h : Jump x y) : B.atTime x = B.atTime y := by
  rw [B.time_eq,B.time_eq,h.2.1,h.2.2,mul_one,mul_zero,add_zero,
    ← B.continuous_time h.1]
  rfl

lemma time_diff (e : x.slot = y.slot) :
    B.atTime y - B.atTime x = (B.slot x.slot).elapsed x.frac y.frac := by
  rw [B.time_eq,B.time_eq,← e,elapsed,along_frac,along_frac]
  ring

end Read

namespace positive
variable (h : B.positive)
include h

lemma duration (i : Fin n) : 0 < along tiny (B.slot i).span :=
  along_pos.mpr (Eventually.mono h fun _ he => he i)

lemma stamp (x : Place n (Value tiny)) :
    ∀ᶠ s in tiny, B.time x s ∈ Icc (B.start x.slot s) (B.stop x.slot s) :=
  (h.and x.inside).mono fun _ he => (B.slot x.slot).instant_mem _ _ (he.1 _) he.2

lemma interval (x : Place n (Value tiny)) : B.atTime x ∈ Icc 0 B.T := by
  apply along_icc.mpr
  filter_upwards [h,h.stamp x] with s hs ht
  have hd : 0 ≤ B.durations s := fun j => (hs j).le
  refine ⟨(tick_nonneg hd _).trans ht.1,ht.2.trans ?_⟩
  rw [B.stop_eq,total,← tick_last]
  exact tick_mono hd x.slot.isLt

lemma mono : Monotone B.atTime := by
  intro x y hxy
  refine pieces hxy (fun a b => B.atTime a ≤ B.atTime b) ?_
    (fun _ _ _ _ hj => (B.jump_time hj).le)
    (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
  intro a _ b _ hab he
  rw [← sub_nonneg,B.time_diff he]
  exact (Place.range hab he).positive (h.duration _)

lemma span (hxy : x ≤ y) : B.atTime y-B.atTime x ≲ₐ B.T :=
  below (sub_nonneg.mpr (h.mono hxy))
    ((sub_le_self _ (h.interval x).1).trans (h.interval y).2)


lemma full (hxy : x ≤ y) (q : ℝ → ℝ)
    (hq : along tiny q ∈ Icc (B.atTime x) (B.atTime y)) :
    ∃ z ∈ Icc x y, B.atTime z = along tiny q := by
  refine Place.cover B.atTime ?_ (fun _ _ => B.jump_time) hxy _ hq
  intro a b _ he t ht
  rw [B.time_eq,B.time_eq,← he] at ht
  let start := along tiny (B.start a.slot)
  let d := along tiny (B.slot a.slot).span
  let u := (t-start)/d
  have hd : 0 < d := h.duration _
  have hu : u ∈ Icc a.pos b.pos := by
    constructor
    · unfold u
      rw [le_div_iff₀ hd,mul_comm,le_sub_iff_add_le']
      exact ht.1
    unfold u
    rw [div_le_iff₀ hd,mul_comm,sub_le_iff_le_add']
    exact ht.2
  have hm : u ∈ Icc (0:Value tiny) 1 := Icc_subset_Icc a.mem.1 b.mem.2 hu
  let z : Place n (Value tiny) := toLex (a.slot,⟨u,hm⟩)
  refine ⟨z,⟨Place.le_iff.mpr (.inr ⟨rfl,hu.1⟩),Place.le_iff.mpr (.inr ⟨he,hu.2⟩)⟩,?_⟩
  rw [B.time_eq]
  change start+d*((t-start)/d) = t
  rw [mul_div_cancel₀ _ hd.ne']
  ring

lemma total_nn : 0 ≤ B.T :=
  along_nn.mpr (Eventually.mono h fun _ hs => Finset.sum_nonneg fun j _ => (hs j).le)

lemma term (i : Fin n) : along tiny (B.slot i).span ≲ₐ B.T :=
  below (h.duration i).le (along_le.mpr (Eventually.mono h fun s hs =>
    Finset.single_le_sum (f := B.durations s) (fun j _ => (hs j).le) (Finset.mem_univ i)))

end positive
end Portion
end Transport
end STLC3
