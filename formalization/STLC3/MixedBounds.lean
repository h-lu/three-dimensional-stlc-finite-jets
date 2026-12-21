/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a b : Coeff ι} {X : System m} {l A : ℝ} {x y : State}

omit [Fintype ι] in
lemma nonnegative_weights (ha : Nonnegative a) (hb : Nonnegative b) (hl : 0 ≤ l) (x : State) :
    Nonnegative (weights a b l x) := by
  intro i t
  exact mul_nonneg hl (add_nonneg (ha i t) (mul_nonneg (norm_nonneg x) (hb i t)))

structure Bounds (hv : ∀ i, InCube (v i)) (X : System m) (a b : Coeff ι) (l : ℝ)
    (x : State) (C : ℝ) : Prop where
  displacement : ∀ t : ℝ, ‖Average.extPath (trace hv X a b l x) t - x‖ ≤ C*|l| * ‖x‖
  comparable : ∀ t : ℝ, ‖x‖ ≤ 2*‖Average.extPath (trace hv X a b l x) t‖
  speed : ∀ t ∈ UnitTime, ∃ u : State,
    HasDerivWithinAt (Average.extPath (trace hv X a b l x)) u UnitTime t ∧
      ‖u‖ ≤ C*|l| * ‖Average.extPath (trace hv X a b l x) t‖
  realize : Nonnegative a → Nonnegative b → 0 ≤ l →
    ∃ (T : ℝ) (w : Signal m) (q : ℝ → State), 0 ≤ T ∧ T ≤ C*l ∧ X.Solves w.val x T q ∧
      (∀ t ∈ Icc 0 T, ‖q t‖ ≤ X.region.r) ∧
      (∀ t : UnitTime, trace hv X a b l x t = q (Clock.time (density (weights a b l x)) t.val)) ∧
      trace hv X a b l x finish = q T

theorem mixed_bounds (hv : ∀ i, InCube (v i)) (X : System m) (hA : 0 < A) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ l in 𝓝 (0:ℝ), ∀ {a b : Coeff ι},
      Parts X v A a b → ∀ {x : State}, ‖x‖ < r →
        Bounds hv X a b l x C ∧
        ∀ {y : State}, ‖y‖ < r →
          ‖shift hv X a b l x - shift hv X a b l y‖ ≤ C*|l| * ‖x-y‖ := by
  obtain ⟨K,r,hK,hr,hu⟩ := shift_estimate hv X hA
  obtain ⟨s,hs,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    ((derivative hv X).and (actual hv X))
  let D := (Fintype.card ι:ℝ)*(A*(X.region.K+2*X.region.M))
  let E := (Fintype.card ι:ℝ)*(2*A)
  let C := max K (max D E)
  have h₁ : K ≤ C := le_max_left _ _
  have h₂ : D ≤ C := le_max_of_le_right (le_max_left _ _)
  have h₃ : E ≤ C := le_max_of_le_right (le_max_right _ _)
  have ht : ∀ᶠ l in 𝓝 (0:ℝ), |l| * (2*A) < s :=
    (show ContinuousAt (fun l : ℝ => |l| * (2*A)) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hs))
  have ht' : ∀ᶠ l in 𝓝 (0:ℝ), K*|l| < 1/2 :=
    (show ContinuousAt (fun l : ℝ => K*|l|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp))
  refine ⟨C,min r (min 1 s),hK.trans_le h₁,by positivity,?_⟩
  filter_upwards [hu,ht,ht'] with l hl hl₁ hl₂ a b h x hx
  obtain ⟨hx₁,hx'⟩ := lt_min_iff.mp hx
  obtain ⟨hx₂,hx₃⟩ := lt_min_iff.mp hx'
  have hw := h.weight_bound l hx₂.le
  obtain ⟨⟨hp,hder⟩,hact⟩ := hd (weights a b l x,x)
    (System.Response.pair_mem_ball (hw.trans_lt hl₁) hx₃)
  obtain ⟨hz,hb⟩ := hl h
  have hu' := hb hx₁ (y := 0) (by simpa using hr)
  rw [hz,sub_zero,sub_zero] at hu'
  have hc := comparable hu' hl₂.le
  refine ⟨⟨fun t => (distance_bound hu' t).trans ?_,hc,?_,?_⟩,?_⟩
  · gcongr
  · intro t ht
    refine ⟨_,hder t ht,(h.rhs_bound hv l t _ hp (hc t)).trans ?_⟩
    change D*|l| * ‖Average.extPath (trace hv X a b l x) t‖ ≤ _
    gcongr
  · intro ha hb hl
    have hn := nonnegative_weights ha hb hl x
    obtain ⟨w,q,hq,hq',he,he'⟩ := hact hn
    refine ⟨_,w,q,duration_nonneg hn,(duration_le _).trans ?_,hq,hq',he,he'⟩
    rw [abs_of_nonneg hl] at hw
    refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) _)).trans ?_
    rw [mul_left_comm, mul_comm l]
    exact mul_le_mul_of_nonneg_right h₃ hl
  intro y hy
  refine (hb hx₁ (lt_min_iff.mp hy).1).trans ?_
  gcongr

end Motion
end STLC3
