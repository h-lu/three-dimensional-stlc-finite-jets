/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlitCrossing
public import STLC3.WideEdge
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

variable {west : Bool} {s' t' : ℝ}


def Visit (F : Frame) (a : ℝ) (p : State) := T F a p = 0 ∧ 0 < Y F p

lemma turn_cont (west : Bool) : Continuous (turn west) := by
  cases west
  · exact continuous_id
  exact continuous_id.neg

@[simp] lemma turn_zero (west : Bool) : turn west 0 = 0 := by cases west <;> simp [turn]

@[simp] lemma turn_eq (west : Bool) : turn west x = 0 ↔ x = 0 := by
  cases west <;> simp [turn]

lemma turn_inj (west : Bool) : Function.Injective (turn west) := by
  cases west
  · exact Function.injective_id
  exact neg_injective

lemma turn_not (west : Bool) (x : ℝ) : turn (!west) x = -turn west x := by
  cases west <;> simp [turn]

lemma plane_equal (ht : T F a p = T F a q) (hy : Y F p = Y F q) : F.P p = F.P q := by
  have hv : T F a (p-q) = 0 := by rw [map_sub,ht,sub_self]
  have he := horizontal_iff.mp hv
  rw [map_sub,map_sub,hy,sub_self,zero_smul] at he
  exact sub_eq_zero.mp he

def affine (u v : ℝ) (s : UnitTime) := u + (v-u)*s.val

lemma affine_cont (u v : ℝ) : Continuous (affine u v) := by unfold affine; fun_prop

@[simp] lemma affine_zero (u v : ℝ) : affine u v 0 = u := by simp [affine]
@[simp] lemma affine_one (u v : ℝ) : affine u v 1 = v := by simp [affine]

lemma affine_strict (h : u < v) : StrictMono (affine u v) :=
  fun i j hh => add_lt_add_right (mul_lt_mul_of_pos_left (show (i:ℝ) < j from hh) (sub_pos.mpr h)) u

lemma affine_mem (h : u < v) (s : UnitTime) : affine u v s ∈ Icc u v := by
  have hm := (affine_strict h).monotone
  simpa using And.intro (hm (show (0:UnitTime) ≤ s from s.2.1)) (hm (show s ≤ (1:UnitTime) from s.2.2))

/-- An interval of the actual continuous projection between visits.
The interiors do not meet the positive ray. -/
structure Excursion (F : Frame) (a : ℝ) (p : ℝ → State) (u v : ℝ) : Prop where
  length : u < v
  cont : ContinuousOn p (Icc u v)
  away : ∀ s ∈ Icc u v, F.P (p s) ≠ 0
  start : Visit F a (p u)
  finish : Visit F a (p v)
  off : ∀ s ∈ Ioo u v, ¬ Visit F a (p s)

def Leaves (F : Frame) (a : ℝ) (p : ℝ → State) (u v : ℝ) (west : Bool) :=
  ∃ s ∈ Ioc u v, 0 < turn west (T F a (p s)) ∧ ∀ t ∈ Icc u s, 0 < Y F (p t)

def Arrives (F : Frame) (a : ℝ) (p : ℝ → State) (u v : ℝ) (west : Bool) :=
  ∃ s ∈ Ico u v, 0 < turn west (T F a (p s)) ∧ ∀ t ∈ Icc s v, 0 < Y F (p t)

namespace Excursion
variable (h : Excursion F a p' u v)
include h

lemma side_cont (west : Bool) :
    ContinuousOn (fun t => turn west (T F a (p' t))) (Icc u v) :=
  (turn_cont west).comp_continuousOn ((T F a).continuous.comp_continuousOn h.cont)

lemma initial_side (he : Leaves F a p' u v west) :
    ∀ᶠ s in 𝓝 (0:UnitTime), s ≠ 0 → 0 < turn west (T F a (p' (affine u v s))) := by
  obtain ⟨w,hw,hh,hp⟩ := he
  have ht : affine u v 0 < w := by simpa using hw.1
  filter_upwards [(affine_cont u v).continuousAt.eventually_lt_const ht] with s hs hs'
  have hl := (affine_strict h.length) (lt_of_le_of_ne (show (0:UnitTime) ≤ s from s.2.1) (Ne.symm hs'))
  rw [affine_zero] at hl
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hs.le ((h.side_cont west).mono (Icc_subset_Icc hl.le hw.2))
    (show (0:ℝ) ∈ Icc _ _ from ⟨he,hh.le⟩)
  have hv : t < w := lt_of_le_of_ne ht.2 (fun e => hh.ne' (e ▸ ht'))
  exact h.off t ⟨hl.trans_le ht.1,hv.trans_le hw.2⟩
    ⟨(turn_eq _).mp ht',hp _ ⟨hl.le.trans ht.1,ht.2⟩⟩

lemma terminal_side (he : Arrives F a p' u v (!west)) :
    ∀ᶠ s in 𝓝 (1:UnitTime), s ≠ 1 → turn west (T F a (p' (affine u v s))) < 0 := by
  obtain ⟨w,hw,hh,hp⟩ := he
  rw [turn_not,neg_pos] at hh
  have ht : w < affine u v 1 := by simpa using hw.2
  filter_upwards [(affine_cont u v).continuousAt.eventually_const_lt ht] with s hs hs'
  have hl := (affine_strict h.length) (lt_of_le_of_ne (show s ≤ (1:UnitTime) from s.2.2) hs')
  rw [affine_one] at hl
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hs.le ((h.side_cont west).mono (Icc_subset_Icc hw.1 hl.le))
    (show (0:ℝ) ∈ Icc _ _ from ⟨hh.le,he⟩)
  have hv : w < t := lt_of_le_of_ne ht.1 (fun e => hh.ne (e.symm ▸ ht'))
  exact h.off t ⟨hw.1.trans_lt hv,ht.2.trans_lt hl⟩
    ⟨(turn_eq _).mp ht',hp _ ⟨ht.1,ht.2.trans hl.le⟩⟩


lemma slit (hl : Leaves F a p' u v west) (hr : Arrives F a p' u v (!west)) :
    Rectangle.Slit (fun s => turn west (T F a (p' (affine u v s))))
      (fun s => Y F (p' (affine u v s))) := by
  have hc := h.cont.comp_continuous (affine_cont u v) (affine_mem h.length)
  refine ⟨(turn_cont west).comp ((T F a).continuous.comp hc),(Y F).continuous.comp hc,
    ?_,?_,?_,h.initial_side hl,h.terminal_side hr,?_⟩
  · intro s
    by_contra! hn
    unfold Rectangle.radius at hn
    have h₁ := abs_nonpos_iff.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hn)
    have h₂ := abs_nonpos_iff.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hn)
    have he := horizontal_iff.mp ((turn_eq west).mp h₁)
    rw [h₂,zero_smul] at he
    exact h.away _ (affine_mem h.length _) he
  · simp only [affine_zero,h.start.1,h.start.2,turn_zero,and_self]
  · simp only [affine_one,h.finish.1,h.finish.2,turn_zero,and_self]
  intro s hs hy
  by_contra! he
  have hu := affine_strict h.length (lt_of_le_of_ne (show (0:UnitTime) ≤ s from s.2.1) he.1.symm)
  have hv := affine_strict h.length (lt_of_le_of_ne (show s ≤ (1:UnitTime) from s.2.2) he.2)
  rw [affine_zero] at hu
  rw [affine_one] at hv
  exact h.off _ ⟨hu,hv⟩ ⟨(turn_eq west).mp hs,hy⟩

theorem cross (h' : Excursion F a q' s' t')
    (hp : Leaves F a p' u v west) (hp' : Arrives F a p' u v (!west))
    (hq : Leaves F a q' s' t' west) (hq' : Arrives F a q' s' t' (!west))
    (ha : Y F (p' u) < Y F (q' s')) (hb : Y F (q' t') < Y F (p' v)) :
    ∃ s ∈ Icc u v, ∃ t ∈ Icc s' t', F.P (p' s) = F.P (q' t) ∧
      ((∃ w ∈ Icc s' t, T F a (q' w) = 0 ∧ Y F (q' w) < 0) ∨
        ∃ w ∈ Icc s v, T F a (p' w) = 0 ∧ Y F (p' w) < 0) := by
  obtain ⟨s,t,hx,hy,he⟩ := (h.slit hp hp').cross (h'.slit hq hq')
    (by simpa using ha) (by simpa using hb)
  refine ⟨_,affine_mem h.length s,_,affine_mem h'.length t,
    plane_equal (turn_inj west hx) hy,?_⟩
  rcases he with ⟨w,hw,hx,hy⟩|⟨w,hw,hx,hy⟩
  · exact .inl ⟨_,⟨(affine_mem h'.length w).1,(affine_strict h'.length).monotone hw.2⟩,
      (turn_eq west).mp hx,hy⟩
  exact .inr ⟨_,⟨(affine_strict h.length).monotone hw.1,(affine_mem h.length w).2⟩,
    (turn_eq west).mp hx,hy⟩

end Excursion

end Cut
end System
end STLC3
