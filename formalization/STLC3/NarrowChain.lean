/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OppositeSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}


def radiusDiff (F : Frame) (N : ℕ) (z : ℕ → ℝ → State) (y : ℝ) :=
  |Y F (z N y) - y|

/-- Finite chain between two visits, parametrized by its first
radius. The order of traversal may be reversed. -/
structure Course (X : System m) (F : Frame) (a : ℝ) (P : State → ℝ → Prop)
    (t : ℝ) (l k n : ℕ) (rev : Bool) (N : ℕ) (z : ℕ → ℝ → State) : Prop where
  node : ∀ j ≤ N, Node (z j)
  start : Tangent F a id (z 0)
  visits : ∀ᶠ y in 𝓝[>] (0:ℝ),
    T F a (z 0 y) = 0 ∧ Y F (z 0 y) = y ∧ T F a (z N y) = 0
  gap : ∀ᶠ y in 𝓝[>] (0:ℝ), y^l ≤ radiusDiff F N z y
  edge : ∀ j < N, Edge X (T F a) P t k n rev (radiusDiff F N z) (z j) (z (j+1))

namespace Course
variable (h : Course X F a P t l k n rev N z')
include h


lemma pos : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < radiusDiff F N z' y :=
  (h.gap.and eventually_mem_nhdsWithin).mono fun _ h => (pow_pos h.2 _).trans_le h.1

lemma tangents {d : ℕ} (hd : d ≤ N)
    (hl : ∀ j ≤ d, Level (T F a) (z' j) 1 0) : Tangent F a id (z' d) := by
  induction d with
  | zero => exact h.start
  | succ d ih =>
    exact (h.edge d hd).tangent (h.node d (by omega)) (h.node _ hd)
      (ih (by omega) (fun j hj => hl j (by omega))) h.pos (hl _ le_rfl)

omit h in
lemma end_rate (ht : Tangent F a id (z' N)) : Rate (radiusDiff F N z') 1 0 := by
  have hh := (ht.axis (Y F)).sub_const 1 |>.abs
  simp only [point_Y,id_eq,sub_self,abs_zero] at hh
  apply Rate.one_iff.mpr
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [radiusDiff,div_sub_one (show 0 < y from hy).ne',abs_div,abs_of_pos (show 0 < y from hy)]

lemma profile (ht : Tangent F a id (z' N)) (hl : ∀ j ≤ N, Level (T F a) (z' j) 1 0) :
    ∃ β c : ℝ, ∃ H : ℕ → ℝ, 1 < β ∧ β < (l:ℝ)+1 ∧ Rate (radiusDiff F N z') β c ∧
      (∀ j ≤ N, Level (T F a) (z' j) β (H j)) ∧ (c ≠ 0 ∨ ∃ j ≤ N, H j ≠ 0) := by
  apply Rate.common (G := fun j y => T F a (z' j y)) (N := N)
    (fun j hj => (h.node j hj).known _) hl _ (end_rate ht)
  · filter_upwards [h.gap] with y hy
    exact hy.trans (le_abs_self _)
  exact one.abs (one.sub ((h.node N le_rfl).known _) identity)

lemma ends (hl : ∀ j ≤ N, Level (T F a) (z' j) β (H j)) :
    H 0 = 0 ∧ H N = 0 := by
  exact ⟨Rate.unique (hl 0 (Nat.zero_le _)) (Rate.zero_of_vanishes (h.visits.mono fun _ h => h.1) _),
    Rate.unique (hl N le_rfl) (Rate.zero_of_vanishes (h.visits.mono fun _ h => h.2.2) _)⟩

lemma zero_profile (hs : NoSweep X F a P t (l+1) k n)
    (ht : ∀ j ≤ N, Tangent F a id (z' j))
    (hb : 1 < β) (hβ : β < (l:ℝ)+1) (hr : Rate (radiusDiff F N z') β c)
    (hl : ∀ j ≤ N, Level (T F a) (z' j) β (H j)) : ∀ j ≤ N, H j = 0 := by
  have hu (j : ℕ) (hj : j < N) (he : H j < H (j+1)) :=
    (h.edge j hj).up (h.node j hj.le) (h.node _ hj) (ht j hj.le) h.pos hr (hl j hj.le) (hl _ hj) he
  have hv (j : ℕ) (hj : j < N) (he : H (j+1) < H j) :=
    (h.edge j hj).down (h.node j hj.le) (h.node _ hj) (ht j hj.le) h.pos hr (hl j hj.le) (hl _ hj) he
  have hw {u v : ℝ} (hh : u < v) : Window (l+1) β u v :=
    ⟨hb.le,by simpa using hβ,hh,fun e => (hb.ne' e).elim⟩
  obtain ⟨h₀,hN⟩ := h.ends hl
  intro s hs'
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · obtain ⟨⟨r,hr,ha,hb⟩,⟨s,hs',hc,hd⟩⟩ := both_edges (R := fun j => H j < 0)
      hs' he (by simp [h₀]) (by simp [hN])
    obtain ⟨i,hi,hu⟩ := hu s hs' (hc.trans_le (le_of_not_gt hd))
    obtain ⟨j,hj,hv⟩ := hv r hr (hb.trans_le (le_of_not_gt ha))
    exact hs.opposed (turn_opposed hi hj) (hw (max_lt hc hb))
      (hu.restrict (le_max_left _ _) (le_of_not_gt hd))
      (hv.restrict (le_max_right _ _) (le_of_not_gt ha))
  obtain ⟨⟨r,hr,ha,hb⟩,⟨s,hs',hc,hd⟩⟩ := both_edges (R := fun j => 0 < H j)
    hs' he (by simp [h₀]) (by simp [hN])
  obtain ⟨i,hi,hu⟩ := hu r hr ((le_of_not_gt ha).trans_lt hb)
  obtain ⟨j,hj,hv⟩ := hv s hs' ((le_of_not_gt hd).trans_lt hc)
  exact hs.opposed (turn_opposed hi hj) (hw (lt_min hb hc))
    (hu.restrict (le_of_not_gt ha) (min_le_left _ _))
    (hv.restrict (le_of_not_gt hd) (min_le_right _ _))



lemma collapse (ht : ∀ j ≤ N, Tangent F a id (z' j))
    (hr : Rate (radiusDiff F N z') β c)
    (hl : ∀ j ≤ N, Level (T F a) (z' j) β 0) : c = 0 := by
  have hv : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y^β :=
    eventually_mem_nhdsWithin.mono fun _ h => Real.rpow_pos_of_pos h β
  have he (j : ℕ) (hj : j ≤ N) : CloseAt (fun y => y^β) (z' 0) (z' j) := by
    induction j with
    | zero => exact .refl _ _
    | succ j ih =>
      have hk := Nat.le_of_succ_le hj
      exact (ih hk).trans ((h.edge j hj).quiet (h.node j hk) (h.node _ hj)
        (ht j hk) h.pos hr (hl j hk) (hl _ hj)) hv
  have hh := ((he N le_rfl).coordinate hv (Y F)).abs
  rw [abs_zero] at hh
  apply hr.unique
  apply hh.congr'
  filter_upwards [h.visits,hv] with y hh hy
  simp only [radiusDiff,hh.2.1,abs_div,abs_of_pos hy]

theorem not_narrow (hs : NoSweep X F a P t (l+1) k n) :
    ¬ ∀ j ≤ N, Level (T F a) (z' j) 1 0 := by
  intro hl
  have ht : ∀ j ≤ N, Tangent F a id (z' j) :=
    fun _ hj => h.tangents hj fun _ hu => hl _ (hu.trans hj)
  obtain ⟨β,c,H,hb,hβ,hr,he,hn⟩ := h.profile (ht _ le_rfl) hl
  have hz := h.zero_profile hs ht hb hβ hr he
  rcases hn with hc|⟨j,hj,hne⟩
  · exact hc (h.collapse ht hr fun j hj => by simpa only [hz _ hj] using he j hj)
  exact hne (hz j hj)

end Course

end Cut
end System
end STLC3
