/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TravelJoin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {L : Axis} {R H C D r s t : ℝ} {x y z : State}

namespace Move
variable {M N : Move}


def LocalEq (M N : Move) (r : ℝ) := ∀ {t : ℝ} {x y : State}, t ∈ Icc 0 r → ‖x‖ ≤ r →
  (M (t,x,y) ↔ N (t,x,y))

lemma Bound.congr (h : M.Bound X L R C r) (he : M.LocalEq N r) :
    N.Bound X L R C r := by
  refine ⟨h.coeff,h.rad,fun ht hx hh => h.sound ht hx ((he ht hx).mpr hh),
    fun ht hx hh => h.dist ht hx ((he ht hx).mpr hh),?_⟩
  intro t x y ht hx hh x' hx'
  obtain ⟨y',hy',hh'⟩ := h.change ht hx ((he ht hx).mpr hh) x' hx'
  exact ⟨y',(he ht hx').mp hy',hh'⟩

def jumps (L : Axis) (R : ℝ) : Move :=
  fun p => 0 ≤ L (p.2.2-p.2.1) ∧ ‖p.2.2-p.2.1‖ ≤ R * L (p.2.2-p.2.1) ∧
    ‖p.2.2-p.2.1‖ ≤ p.1

lemma jumps_rel (L : Axis) (R : ℝ) : Rel (jumps L R) := by
  have h := Func.snd (E := ℝ) (F := State × State)
  have d := (Func.snd.comp h).sub (Func.fst.comp h)
  have a := (Func.linear L).comp d
  exact ((Func.const 0).le a).and ((d.norm.le ((Func.const R).mul a)).and (d.norm.le Func.fst))

theorem jumps_valid (X : System m) (L : Axis) (R : ℝ) : (jumps L R).Valid X L := by
  have hc : 1 ≤ 1+‖L‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨jumps_rel L R,by simp [jumps],R,1+‖L‖,1,hc,one_pos,?_,?_,?_⟩
  · intro t x y ht _ hh
    have hh' := (le_abs_self (L (y-x))).trans (L.le_opNorm _)
    refine ⟨_,_,Route.jump hh.2.1 hh.1,?_⟩
    linarith only [ht.1,hh',mul_le_mul_of_nonneg_left hh.2.2 (norm_nonneg L)]
  · exact fun ht _ hh => hh.2.2.trans (le_mul_of_one_le_left ht.1 hc)
  intro t x y ht hx hh x' _
  refine ⟨y+(x'-x),?_,?_⟩
  · unfold jumps at *
    simp only [show y+(x'-x)-x' = y-x by abel]
    exact hh
  rw [add_sub_cancel_left,sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg (by positivity) ht.1) (norm_nonneg _)

/-- Insert only identity moves at unused positions. -/
lemma Valid.pad (h : M.Valid X L) {n k : ℕ} (hn : n ≤ k) (ht : 0 ≤ t)
    (hp : M.many n (t,x,y)) : M.many k (t,x,y) := by
  induction k,hn using Nat.le_induction with
  | base => exact hp
  | succ k _ ih => exact ⟨x,h.hold x t ht,ih⟩

lemma many_mono (h : ∀ z, M z → N z) (n : ℕ) (z) (hh : M.many n z) : N.many n z := by
  induction n generalizing z with
  | zero => exact hh
  | succ n ih =>
    obtain ⟨u,h1,h2⟩ := hh
    exact ⟨u,h _ h1,ih _ h2⟩

lemma many_add {n k : ℕ} (hm : M.many n (t,x,y)) (hn : M.many k (t,y,z)) :
    M.many (n+k) (t,x,z) := by
  induction n generalizing x with
  | zero =>
    change x = y at hm
    rwa [zero_add,hm]
  | succ n ih =>
    obtain ⟨u,h1,h2⟩ := hm
    rw [Nat.succ_add]
    exact ⟨u,h1,ih h2⟩

end Move
end System
end STLC3
