/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

def Gauge.marked (T : Gauge κ) (G : FlowWord κ n) : Set κ :=
  {b | ∃ i, G.l i = b ∧ T.speed G i 0 b ≪ₐ 1}

/-- The choice of letters is intrinsic to the whole group. -/
structure Calibrated (G : FlowWord κ n) (T : Gauge κ) (o : κ → Option ℕ) : Prop
    extends G.Fits T o where
  uniform : ∀ i j u v, Inside u → Inside v → G.l i = G.l j →
    T.speed G i u (G.l i) - T.speed G j v (G.l j) ≪ₐ 1
  minor : ∀ i u, Inside u → T.speed G i u (G.l i) ≪ₐ 1 →
    T.speed G i u (G.l i) ≲ₐ T.σ ∧ 1 ≲ₐ T.d (G.l i) ∧ T.S * T.U/T.V ≲ₐ G.x i u ∧
      G.jx i u ≲ₐ G.x i u

namespace Calibrated
variable (h : G.Calibrated T o)
include h

lemma faint (i : Fin n) (hu : Inside u) (hi : G.l i ∈ T.marked G) :
    T.speed G i u (G.l i) ≪ₐ 1 := by
  obtain ⟨j,hj,hj'⟩ := hi
  rw [← hj] at hj'
  simpa only [sub_add_cancel] using (h.uniform i j _ _ hu left_in hj.symm).add hj'

lemma high (i : Fin n) (hu : Inside u) (hi : G.l i ∉ T.marked G) :
    1 ≲ₐ T.speed G i u (G.l i) := by
  by_contra hn
  exact hi ⟨i,rfl,by simpa only [sub_add_cancel] using
    (h.uniform i i _ _ left_in hu rfl).add (smaller hn)⟩

lemma major (i : Fin n) (hu : Inside u) (hi : 1 ≲ₐ T.speed G i u (G.l i)) :
    G.l i ∉ T.marked G := fun hm => (h.faint i hu hm).not_ge one_ne_zero hi

lemma time_unit (i : Fin n) (hi : G.l i ∈ T.marked G) : 1 ≲ₐ T.d (G.l i) :=
  (h.minor i _ left_in (h.faint i left_in hi)).2.1

lemma charge (hm : (T.marked G).Nonempty) : G.charge ≲ₐ T.S := by
  obtain ⟨b,hb⟩ := hm
  obtain ⟨i,rfl⟩ := h.occurs b
  simpa only [one_mul] using ((h.time_unit i hb).mul_right _).trans (h.payments _)

lemma marks (hm : (T.marked G).Nonempty) : (T.portion G (T.marked G)).Marks := by
  refine ⟨hm,?_,fun i hi => h.high i left_in hi⟩
  intro i hi
  have he : along tiny (T.portion G (T.marked G)).σ = T.σ := h.σactual
  rw [he]
  exact (h.minor i _ left_in (h.faint i left_in hi)).1

lemma costly (i j : Fin n) (hi : G.l i ∈ T.marked G ∨ G.l j ∈ T.marked G) :
    (T.portion G (T.marked G)).costly i j := by
  let B := T.portion G (T.marked G)
  have hp : 0 < B.speed i 1 := h.moving_speed i right_in
  have hq : 0 < B.speed j 0 := h.moving_speed j left_in
  change B.costly i j
  unfold Portion.costly Portion.lo Portion.hi
  rcases le_total (B.speed i 1) (B.speed j 0) with he|he
  · left
    rw [min_eq_left he,div_self hp.ne',mul_one]
    have hm : G.l i ∈ T.marked G := hi.elim id fun hj => by
      by_contra hn
      exact h.major j left_in ((h.high i right_in hn).trans (below hp.le he)) hj
    change 1 ≲ₐ along tiny (T.clock (G.l i))
    rw [h.clock]
    exact h.time_unit i hm
  right
  rw [min_eq_right he,div_self hq.ne',mul_one]
  have hm : G.l j ∈ T.marked G := hi.elim (fun hx => by
    by_contra hn
    exact h.major i right_in ((h.high j left_in hn).trans (below hq.le he)) hx) id
  change 1 ≲ₐ along tiny (T.clock (G.l j))
  rw [h.clock]
  exact h.time_unit j hm

end Calibrated
end Transport.FlowWord

end STLC3
