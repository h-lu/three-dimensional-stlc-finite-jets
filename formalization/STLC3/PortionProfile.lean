/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionLinked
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

structure Geometry (B : Portion κ n) (m : ℕ) : Prop where
  reduced : Reduced B.l
  linked : B.Linked
  checked : ∀ i, (B.slot i).Checked B.Y B.d (m+2)
  closure : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ s in tiny, ∀ i, (B.slot i).Closed B.Y B.d m L s
  short : B.T ≪ₐ 1

/-- Witnesses for all the real time signals in a finite portion. -/
structure Profile (B : Portion κ n) (m : ℕ) where
  geometry : B.Geometry m
  C : Fin n → ℝ
  M : Fin n → ℝ
  L : ℝ
  g : Fin n → Domain → ℝ
  valid : ∀ᶠ s in tiny, ∀ i, (B.slot i).Valid B.Y B.d m (C i) L (M i) (g i) s

namespace Geometry
variable (h : B.Geometry m)
include h

lemma positive : B.positive :=
  eventually_all.mpr fun i => (h.checked i).time.filter_mono tiny_le

lemma length (i : Fin n) : along tiny (B.slot i).span ≪ₐ 1 :=
  (h.positive.term i).faint h.short

lemma connected : ∀ᶠ s in tiny, B.Connected s := h.linked.connected h.checked

lemma profile [Finite κ] : Nonempty (B.Profile m) := by
  obtain ⟨L,hl,hc⟩ := h.closure
  choose C M g hg using fun i => (h.checked i).valid hl (hc.mono fun _ he => he i)
  exact ⟨⟨h,C,M,L,g,eventually_all.mpr hg⟩⟩

end Geometry

lemma positive.onTime (h : B.positive) (f : Fin n → Domain → ℝ) (x : Place n (Value tiny)) :
    ∀ᶠ s in tiny, B.onSlot f x.slot s (B.time x s) = f x.slot (s,x.frac s) :=
  Eventually.mono h fun _ he => (B.slot x.slot).pulled _ _ (he _) _ _

lemma positive.stitched_value (h : B.positive) (hf : ∀ᶠ s in tiny, Meets f s)
    (x : Place n (Value tiny)) :
    along tiny (fun s => B.stitched f s (B.time x s)) = get f x := by
  apply along_eq.mpr
  filter_upwards [h,hf,h.stamp x,h.onTime f x] with s hs he ht hv
  exact ((Running.stitched_eq hs he _ ht).symm.trans hv)

lemma positive.opened_bound (h : B.positive) (f : Fin n → Domain → ℝ)
    (x : Place n (Value tiny)) :
    along tiny (fun s => B.opened f s (B.time x s)) ≲ₐ get f x := by
  apply weak
  rw [← along_abs,Place.get,OnStrip.observe,← along_abs,along_le]
  filter_upwards [h,h.stamp x,h.onTime f x] with s hs ht hv
  rcases Running.opened_cases hs f ht with he|he
  · rw [he,abs_zero]; exact abs_nonneg _
  rw [he,hv]

lemma positive.same_switch (h : B.positive) (hf : ∀ᶠ s in tiny, Meets f s)
    (he : Jump x y) : get f x = get f y := by
  rw [← h.stitched_value hf x,← h.stitched_value hf y]
  exact along_eq.mpr ((along_eq.mp (B.jump_time he)).mono fun s hs => congrArg (B.stitched f s) hs)

namespace Profile
variable (H : B.Profile m)

def α := B.opened H.g
def force (B : Portion κ n) := B.opened (fun i => (B.slot i).g)
def e (B : Portion κ n) (s : ℝ) := B.ξ s/B.σ s
def chain (B : Portion κ n) (m : ℕ) (r : κ) (s : ℝ) :=
  capped m (fun k => B.stitched (B.signal r k) s)
def bound (i : Fin n) := 2*H.C i + 2*H.M i*((m+1:ℕ):ℝ)*H.L
def constant := ∑ i, H.bound i

lemma nonneg (i : Fin n) : 0 ≤ H.bound i := by
  obtain ⟨s,hs⟩ := H.valid.exists
  have hc := (hs i).shift
  have hm := (hs i).limit
  have hl := (hs i).cutoff
  unfold bound
  positivity

lemma limit (i : Fin n) : H.bound i ≤ H.constant :=
  Finset.single_le_sum (f := H.bound) (fun j _ => H.nonneg j) (Finset.mem_univ i)

include H in
lemma load (x : Place n (Value tiny)) :
    along tiny (fun s => force B s (B.time x s)) ≲ₐ
      along tiny B.σ * |get (fun i => (B.slot i).S) x| + |get B.price x| := by
  have he := H.geometry.positive.opened_bound (fun i => (B.slot i).g) x
  rw [Place.get,OnStrip.observe] at he
  simp only [Slot.g,along_add,along_mul,along_abs] at he
  exact he

include H in
lemma level (r : κ) (k : ℕ) (hk : k < m+2) (x : Place n (Value tiny)) :
    along tiny (fun s => chain B m r s k (B.time x s)) = get (B.signal r k) x := by
  simp only [chain,capped,ite_eq_left hk]
  exact H.geometry.positive.stitched_value
    (H.geometry.connected.mono fun _ hs => hs.signal _ _) x

end Profile
end Portion
end Transport
end STLC3
