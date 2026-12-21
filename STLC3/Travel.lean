/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedFront
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {L : Axis} {R H C D r s t : ℝ} {x y z : State}


abbrev Move := ℝ × State × State → Prop

namespace Move
variable {M N : Move}

/-- Effect of a simultaneous change of the initial point. The
same constant works at every time below the indicated threshold. -/
def Stable (M : Move) (C r t : ℝ) (x y : State) :=
  ∀ x' : State, ‖x'‖ ≤ r → ∃ y', M (t,x',y') ∧ ‖(y'-y)-(x'-x)‖ ≤ C*t*‖x'-x‖

structure Bound (M : Move) (X : System m) (L : Axis) (R C r : ℝ) : Prop where
  coeff : 1 ≤ C
  rad : 0 < r
  sound : ∀ {t x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → M (t,x,y) →
    ∃ τ d, X.Route L R x y τ d 0 ∧ τ+d ≤ C*t
  dist : ∀ {t x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → M (t,x,y) → ‖y-x‖ ≤ C*t
  change : ∀ {t x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → M (t,x,y) → M.Stable C r t x y

/-- A finite-dimensional relation with a time budget. Several
consecutive pieces can each use the full budget. -/
structure Valid (M : Move) (X : System m) (L : Axis) : Prop where
  tame : Rel M
  hold : ∀ x : State, ∀ t : ℝ, 0 ≤ t → M (t,x,x)
  local_bound : ∃ R C r, M.Bound X L R C r

lemma Bound.pos (h : M.Bound X L R C r) : 0 < C := zero_lt_one.trans_le h.coeff

lemma Bound.mono (h : M.Bound X L R C r) (hR : R ≤ H) (hc : C ≤ D) (hs : 0 < s)
    (hr : s ≤ r) : M.Bound X L H D s := by
  refine ⟨h.coeff.trans hc,hs,?_,?_,?_⟩
  · intro t x y ht hx hm
    obtain ⟨τ,d,hh,he⟩ := h.sound ⟨ht.1,ht.2.trans hr⟩ (hx.trans hr) hm
    exact ⟨τ,d,hh.widen hR,he.trans (mul_le_mul_of_nonneg_right hc ht.1)⟩
  · intro t x y ht hx hm
    exact (h.dist ⟨ht.1,ht.2.trans hr⟩ (hx.trans hr) hm).trans
      (mul_le_mul_of_nonneg_right hc ht.1)
  intro t x y ht hx hm x' hx'
  obtain ⟨y',hh,he⟩ := h.change ⟨ht.1,ht.2.trans hr⟩ (hx.trans hr) hm x' (hx'.trans hr)
  exact ⟨y',hh,he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht.1)
    (norm_nonneg _))⟩

lemma Valid.common (h : M.Valid X L) {Y : System m} {A : Axis} (h' : N.Valid Y A) :
    ∃ R C r, M.Bound X L R C r ∧ N.Bound Y A R C r := by
  obtain ⟨R,C,r,hm⟩ := h.local_bound
  obtain ⟨H,D,s,hn⟩ := h'.local_bound
  have hh := lt_min hm.rad hn.rad
  exact ⟨max R H,max C D,min r s,hm.mono (le_max_left _ _) (le_max_left _ _) hh
    (min_le_left _ _),hn.mono (le_max_right _ _) (le_max_right _ _) hh (min_le_right _ _)⟩

def choose (M N : Move) : Move := fun p => M p ∨ N p

theorem Valid.choose (h : M.Valid X L) (h' : N.Valid X L) : (M.choose N).Valid X L := by
  obtain ⟨R,C,r,hm,hn⟩ := h.common h'
  refine ⟨h.tame.or h'.tame,fun x t ht => .inl (h.hold x t ht),R,C,r,hm.coeff,hm.rad,?_,?_,?_⟩
  · exact fun ht hx hh => Or.elim hh (hm.sound ht hx) (hn.sound ht hx)
  · exact fun ht hx hh => Or.elim hh (hm.dist ht hx) (hn.dist ht hx)
  intro t x y ht hx hh x' hx'
  rcases hh with hh|hh
  · obtain ⟨y',hp,he⟩ := hm.change ht hx hh x' hx'
    exact ⟨y',.inl hp,he⟩
  obtain ⟨y',hp,he⟩ := hn.change ht hx hh x' hx'
  exact ⟨y',.inr hp,he⟩

def seq (M N : Move) : Move := fun p => ∃ z, M (p.1,p.2.1,z) ∧ N (p.1,z,p.2.2)

lemma seq_rel (h : Rel M) (h' : Rel N) : Rel (M.seq N) := by
  have hp := Func.fst (E := ℝ × State × State) (F := State)
  have ht := Func.fst.comp hp
  have hx := Func.fst.comp (Func.snd.comp hp)
  have hy := Func.snd.comp (Func.snd.comp hp)
  exact ((h.comp (ht.prod (hx.prod Func.snd))).and
    (h'.comp (ht.prod (Func.snd.prod hy)))).ex

end Move
end System
end STLC3
