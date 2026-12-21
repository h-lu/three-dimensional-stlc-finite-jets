/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Blocks
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- Positions have labels and price factors. Times are separately varied. -/
abbrev Layout (m : ℕ) := List (Label m × ℝ)
abbrev Plan (m : ℕ) := List ((Label m × ℝ) × ℝ)

/-- The four entries are the endpoint, the original cut weight, the
coefficient of the price parameter, and the total listed time. -/
abbrev Offer := (State × ℝ) × ℝ × ℝ

variable {m : ℕ}

namespace Plan

def layout (w : Plan m) : Layout m := w.map Prod.fst

def schedule (w : Plan m) : Schedule m :=
  w.map (fun a => (a.1.1,fun _ => a.2))

def Positive (w : Plan m) := w.schedule.Positive ()

def time (w : Plan m) := w.schedule.time ()

def cost (w : Plan m) : ℝ := (w.map (fun p => p.1.2 * p.2)).sum

def finish (w : Plan m) (X : System m) (a : State) := X.run w.schedule () a

def record (w : Plan m) (X : System m) (s : State × ℝ) : Offer :=
  ((w.finish X s.1,s.2),w.cost,w.time)

variable {w v : Plan m} {p : (Label m × ℝ) × ℝ} {X : System m} {a : State}

@[simp] lemma layout_append : layout (w ++ v) = w.layout ++ v.layout := by simp [layout]

@[simp] lemma pos_append : Positive (w ++ v) ↔ w.Positive ∧ v.Positive := by
  simp [Positive,schedule]

@[simp] lemma pos_cons : Positive (p :: w) ↔ 0 ≤ p.2 ∧ w.Positive := by
  simp [Positive,schedule]

@[simp] lemma pos_nil : Positive ([] : Plan m) := by simp [Positive,schedule,Word.Positive]

@[simp] lemma time_append : time (w ++ v) = w.time + v.time := by simp [time,schedule]

@[simp] lemma time_cons : time (p :: w) = p.2 + w.time := by simp [time,schedule]

@[simp] lemma time_nil : time ([] : Plan m) = 0 := rfl

@[simp] lemma cost_append : cost (w ++ v) = w.cost + v.cost := by simp [cost]

@[simp] lemma cost_cons : cost (p :: w) = p.1.2 * p.2 + w.cost := by simp [cost]

@[simp] lemma cost_nil : cost ([] : Plan m) = 0 := rfl

lemma finish_append : finish (w ++ v) X a = v.finish X (w.finish X a) := by
  simp [finish,schedule,System.run_append]

lemma finish_cons : finish (p :: w) X a =
    w.finish X (X.evolve (corner_cube p.1.1) p.2 a) := rfl

@[simp] lemma finish_nil : finish ([] : Plan m) X a = a := rfl

lemma Positive.time_nonneg (hw : w.Positive) : 0 ≤ w.time := Word.Positive.time_nonneg hw

lemma Positive.time_le_cost (hw : w.Positive) (h : ∀ i ∈ w.layout, 1 ≤ i.2) :
    w.time ≤ w.cost := by
  induction w with
  | nil => exact le_rfl
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := pos_cons.mp hw
    simp only [layout,List.map_cons,List.forall_mem_cons] at h
    rw [time_cons,cost_cons]
    exact add_le_add (le_mul_of_one_le_left hp h.1) (ih hw h.2)

lemma Positive.cost_le {C : ℝ} (hw : w.Positive) (h : ∀ i ∈ w.layout, i.2 ≤ C) :
    w.cost ≤ C*w.time := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := pos_cons.mp hw
    simp only [layout,List.map_cons,List.forall_mem_cons] at h
    rw [time_cons,cost_cons,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h.1 hp) (ih hw h.2)

lemma split {L R : Layout m} {i : Label m × ℝ}
    (h : w.layout = L ++ i :: R) :
    ∃ (u v : Plan m) (t : ℝ), w = u ++ (i,t) :: v ∧ u.layout = L ∧ v.layout = R := by
  obtain ⟨u,l,rfl,hu,hl⟩ := List.map_eq_append_iff.mp h
  obtain ⟨⟨j,t⟩,v,rfl,rfl,hv⟩ := List.map_eq_cons_iff.mp hl
  exact ⟨u,v,t,rfl,hu,hv⟩

end Plan

namespace System

def offers (X : System m) (S : Set (State × ℝ)) (L : Layout m) (T : ℝ) : Set Offer :=
  {o | ∃ (s : State × ℝ), s ∈ S ∧ ∃ w : Plan m, w.layout = L ∧ w.Positive ∧
      w.time ≤ T ∧ w.record X s = o}

variable {X : System m} {T : ℝ} {S : Set (State × ℝ)} {L : Layout m} {o : Offer}

lemma offers_origin (hS : 0 ∈ S) (hT : 0 ≤ T) : 0 ∈ X.offers S L T := by
  let w : Plan m := L.map (fun i => (i,0))
  refine ⟨0,hS,w,by simp [w,Plan.layout,Function.comp_def],?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ‹i ∈ w›
    exact le_rfl
  · simpa [Plan.time,Plan.schedule,w,Word.time,Function.comp_def] using hT
  · suffices w.finish X 0 = 0 ∧ w.cost = 0 ∧ w.time = 0 by
      exact Prod.ext (Prod.ext this.1 rfl) (Prod.ext this.2.1 this.2.2)
    unfold w
    induction L with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons i l ih =>
      simpa only [List.map_cons,Plan.finish_cons,evolve_zero,Plan.cost_cons,mul_zero,
        zero_add,Plan.time_cons] using ih

lemma offers_bounds (h : o ∈ X.offers S L T) (hL : ∀ i ∈ L, 1 ≤ i.2)
    (hS : ∀ s ∈ S, 0 ≤ s.2) :
    0 ≤ o.1.2 ∧ 0 ≤ o.2.2 ∧ o.2.2 ≤ o.2.1 ∧ o.2.2 ≤ T := by
  obtain ⟨s,hs,w,rfl,hw,ht,rfl⟩ := h
  exact ⟨hS s hs,hw.time_nonneg,hw.time_le_cost hL,ht⟩


def extendOffer (X : System m) (i : Label m × ℝ) (p : Offer × ℝ) : Offer :=
  ((X.evolve (corner_cube i.1) p.2 p.1.1.1,p.1.1.2),p.1.2.1 + i.2*p.2,p.1.2.2 + p.2)

lemma offers_append (i : Label m × ℝ) :
    X.offers S (L ++ [i]) T = X.extendOffer i ''
      ((X.offers S L T ×ˢ Icc 0 T) ∩ {p : Offer × ℝ | p.1.2.2 + p.2 ≤ T}) := by
  have he (s : State × ℝ) (w : Plan m) (t : ℝ) :
      (w ++ [(i,t)] : Plan m).record X s = X.extendOffer i (w.record X s,t) := by
    simp [Plan.record,Plan.finish_append,Plan.finish_cons,extendOffer]
  ext o
  constructor
  · rintro ⟨s,hs,w,hw,hp,ht,rfl⟩
    obtain ⟨v,u,t,rfl,hv,hu⟩ := Plan.split hw
    have huu := List.map_eq_nil_iff.mp hu
    subst u
    simp only [Plan.pos_append,Plan.pos_cons,Plan.pos_nil,and_true] at hp
    simp only [Plan.time_append,Plan.time_cons,Plan.time_nil,add_zero] at ht
    refine ⟨(v.record X s,t),⟨⟨⟨s,hs,v,hv,hp.1,?_,rfl⟩,hp.2,?_⟩,ht⟩,(he s v t).symm⟩
    · linarith [hp.2]
    · linarith [hp.1.time_nonneg]
  · rintro ⟨⟨o,t⟩,⟨⟨ho,ht⟩,hsum⟩,rfl⟩
    change o ∈ X.offers S L T at ho
    obtain ⟨s,hs,w,rfl,hp,_,rfl⟩ := ho
    refine ⟨s,hs,w ++ [(i,t)],by rw [Plan.layout_append]; rfl,?_,?_,he s w t⟩
    · simp [hp,show 0 ≤ t from ht.1]
    · simp only [Plan.time_append,Plan.time_cons,Plan.time_nil,add_zero]
      exact hsum

end System
end STLC3
