/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

open FastSector
variable {ν : Power} {σ : ℝ}

variable {C : Finset Power}


abbrev Colors (C : Finset Power) := ↥C → Bool × Bool

def paint (h : f.Node a I) (V : View H) (C : Finset Power) (p : ℕ) : Colors C :=
  fun ν => rank (ratio V ν.val (pointTime f (h.markTime p)))

def scaleLength (C : Finset Power) (M : ℕ) := Fintype.card (Colors C) * M

lemma repeat_paint (T : ℕ → Colors C) (hb : l + scaleLength C M ≤ r) :
    ∃ p q, l ≤ p ∧ p+M ≤ q ∧ q ≤ r ∧ T p = T q := by
  let N := Fintype.card (Colors C)
  let b (i : Fin (N+1)) := l + i.val * M
  obtain ⟨x,y,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (T ∘ b)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hh (x y : Fin (N+1)) (hl : x < y) : b x+M ≤ b y := by
    have hm := Nat.mul_le_mul_right M hl
    rw [Nat.succ_mul] at hm
    unfold b
    omega
  have hr (i) : b i ≤ r :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right M (Nat.le_of_lt_succ i.isLt)) _).trans hb
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨b x,b y,Nat.le_add_right ..,hh x y h,hr y,he⟩
  exact ⟨b y,b x,Nat.le_add_right ..,hh y x h,hr x,he.symm⟩

/-- Simultaneous comparison for arbitrary selected states in the retained
string of whole groups. -/
structure Stable (h : f.Node a I) (V : View H) (C : Finset Power) (l r : ℕ) : Prop
    extends h.Window V l r where
  agree : ∀ ν ∈ C, ∀ P Q, h.Inside l r P → h.Inside l r Q →
    rank (ratio V ν P) = rank (ratio V ν Q)

variable {h}

lemma Window.cut (W : h.Window V l r) (ho : OrderedPowers f V σ) (hs : σ ≠ 0)
    (hb : l + scaleLength C M ≤ r) :
    ∃ p, h.Stable V C p (p+M) := by
  obtain ⟨p,q,hp,hq,hr,he⟩ := repeat_paint (h.paint V C) hb
  have U := W.restrict hp ((Nat.le_add_right ..).trans hq) hr
  refine ⟨p,W.restrict hp (Nat.le_add_right ..) (hq.trans hr),?_⟩
  intro ν hν P Q hP hQ
  have hu : ∀ R, h.Inside p (p+M) R → h.Inside p q R := by
    intro R hR
    filter_upwards [hR,f.dur_nonneg.filter_mono tiny_le] with s hu ht
    exact image_mono (Icc_subset_Icc le_rfl (h.clock_le ht hq)) hu
  have ha := congrFun he ⟨ν,hν⟩
  exact (U.between ho hs (hu _ hP) (ν := ν) ha).symm.trans (U.between ho hs (hu _ hQ) ha)

end Node
end Hierarchy.Family
end STLC3
