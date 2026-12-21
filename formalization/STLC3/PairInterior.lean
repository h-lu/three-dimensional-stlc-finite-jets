/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlanShift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Plan

variable {m : ℕ} {X : System m} {B : X.Region} {δ : ℝ} {a : State}
    {w u v z : Plan m} {p : Axis} {l K : ℝ} {i j : Label m × ℝ} {t r : ℝ}

/-- A chart with a strict margin for all prefix endpoints. -/
structure Inside (w : Plan m) (B : X.Region) (δ : ℝ) (a : State) : Prop
    extends Fits w B δ a where
  margin : ‖a‖ + B.M*w.time < δ

lemma Inside.interior (h : Inside (w ++ v) B δ a) : ‖w.finish X a‖ < δ := by
  have hp := (pos_append.mp h.pos).2.time_nonneg
  refine h.toFits.first.bound.trans_lt (lt_of_le_of_lt ?_ h.margin)
  rw [time_append]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp) B.Mpos.le)

lemma Inside.rest (h : Inside (w ++ v) B δ a) : Inside v B δ (w.finish X a) := by
  refine ⟨h.toFits.rest,?_⟩
  have hh := h.margin
  rw [time_append,mul_add] at hh
  linarith [h.toFits.first.bound]

namespace Paired

theorem pairing (h : Paired (w ++ (i,t)::v) X p a l)
    (hf : Fits (w ++ (i,t)::v) B δ a) (hr : r ∈ Icc 0 t) :
    let q := X.evolve (corner_cube i.1) r (w.finish X a)
    let b := pull ((i,t-r)::v) X p q;
    -(l*i.2) ≤ b (X.vertex i.1 q) ∧ (0 < t → b (X.vertex i.1 q) = -(l*i.2)) := by
  dsimp only
  rw [hf.rest.own_segment _ hr]
  exact h rfl

theorem start (h : Paired (w ++ (i,t)::v) X p a l)
    (hf : Fits (w ++ (i,t)::v) B δ a) :
    -(l*i.2) ≤ atCut X p a w ((i,t)::v) i.1 ∧
      (0 < t → atCut X p a w ((i,t)::v) i.1 = -(l*i.2)) := by
  have hn : 0 ≤ t := (pos_cons.mp (pos_append.mp hf.pos).2).1
  have hh := h.pairing hf (left_mem_Icc.mpr hn)
  dsimp only at hh
  rw [hf.chart.zero i.1 hf.rest.start,sub_zero] at hh
  exact hh

theorem after_idle (h : Paired (w ++ (i,t)::(u ++ v)) X p a l)
    (hf : Inside (w ++ (i,t)::(u ++ v)) B δ a) (hu : Idle u) :
    -(l*i.2) ≤ atCut X p a (w ++ [(i,t)] ++ u) v i.1 := by
  have he : w ++ (i,t) :: (u ++ v) = w ++ [(i,t)] ++ (u ++ v) := by simp
  rw [he] at hf
  rw [← atCut_idle hu hf.toFits hf.interior]
  unfold atCut
  rw [finish_append,finish_cons,finish_nil]
  exact (h (u := w) (v := u ++ v) (i := i) (t := t) rfl).1

theorem efficient (h : Paired z X p a l) (hf : Inside z B δ a)
    (hl : 0 < l) (hs : z.layout.Spread K) (hK : 1 ≤ K)
    (hp : ∀ i ∈ z.layout, 0 ≤ i.2) : z.Efficient := by
  intro w u v i j t r he hu hr hi
  subst z
  have hh := h.after_idle hf hu
  have h₁ := hp i (by simp [layout])
  have hij : i.2 < j.2 := (le_mul_of_one_le_left h₁ hK).trans_lt hs.lt
  have he' : w ++ (i,t) :: (u ++ (j,r) :: v) =
      w ++ [(i,t)] ++ u ++ (j,r) :: v := by simp
  rw [he'] at h hf
  have hj := (h.start hf.toFits).2 hr
  rw [hi,hj] at hh
  exact (neg_lt_neg (mul_lt_mul_of_pos_left hij hl)).not_ge hh

theorem uncovered {c : Label m} {I : List (Label m)} (h : Paired z X p a l)
    (hf : Inside z B δ a) (hc : c ∈ I)
    (ht : ∀ i ∈ z.layout, p (X.vertex c (z.finish X a)) < -(l*i.2)) :
    ¬ z.Covered I := by
  rintro ⟨w,u,rfl,hu,he⟩
  obtain ⟨s,q,i,t,rfl,rfl⟩ := split_letter (he c hc)
  have hbad := ht i (by simp [layout])
  have h₁ : w ++ (s ++ (i,t)::q) = (w ++ s) ++ (i,t)::(q ++ []) := by simp
  rw [h₁] at h hf hbad
  have hh := h.after_idle hf (idle_cons.mp (idle_append.mp hu).2).2
  simp only [atCut,pull_nil,List.append_assoc,List.singleton_append,List.append_nil] at hh hbad
  exact hbad.not_ge hh

end Paired
end Plan
end STLC3
