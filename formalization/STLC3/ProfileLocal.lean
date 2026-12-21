/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

namespace Duo
variable {D : Duo X}

variable {h ζ θ δ : ℝ} {W : Row} {p q : Pair} {J : Space → State}
    {Y : ℝ → ℝ}

structure Enables (D : Duo X) (M : Pattern) (e : State) (ε η r τ : ℝ) : Prop where
  idle : ∀ x : State, ‖x‖ < r → D.test M (τ,x,x)
  play : ∀ {Q A : ℝ → State} {k : ℝ → ℝ} {m : ℝ}
    {p : Parameters M × ℝ × ℝ}, p ∈ (D.formula M).capped.box →
    (∀ t ∈ UnitTime, ‖Q t‖ < r) →
    ContinuousOn k UnitTime → (∀ t ∈ UnitTime, 0 ≤ k t ∧ m ≤ k t) →
    (∀ t ∈ UnitTime, HasDerivWithinAt Q (A t) UnitTime t) →
    (∀ t ∈ UnitTime,
      ‖A t-Remove.drive X D.fields (D.coeff M (Q 0) τ p) t (Q t)-k t • e‖ ≤ η*k t) →
    Hit (D.test M) τ e ε m (Q 0) (Q 1)

theorem enables (D : Duo X) (M : Pattern) (e : State) (hε : 0 < ε) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), D.Enables M e ε η r t := by
  obtain ⟨u,η,hu,hη,hm⟩ := Remove.motion D.cube X e hε
  have hh : ∀ᶠ z in 𝓝 (0 : Coeff Bool × State), ‖z.1‖ < u :=
    small_norm continuousAt_fst rfl hu
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp
    (((D.formula M).capped.small hh).and (continuousAt_snd.eventually (D.idle M)))
  refine ⟨min r u,η,lt_min hr hu,hη,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with t ht ht'
  have ht₀ : 0 ≤ t := le_of_lt ht
  have hb {x : State} (hx : ‖x‖ < min r u) : (t,x) ∈ ball (0:ℝ × State) r := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht₀]
    exact max_lt ht' (lt_min_iff.mp hx).1
  refine ⟨fun x hx => (hs _ (hb hx)).2 t ht₀,?_⟩
  intro Q A k m p hp hq hk h₁ ha hd
  have hc := (hs _ (hb (hq 0 (left_mem_Icc.mpr zero_le_one)))).1 p hp
  refine ⟨(D.formula M).capped.run D.cube X p t (Q 0),(D.cap_test ht₀ M (Q 0) _).mp ⟨p,hp,rfl⟩,?_⟩
  exact hm hc (fun s h => (lt_min_iff.mp (hq s h)).2) hk h₁ ha hd

lemma Enables.mono {u d : ℝ} (h : D.Enables M e ε η r τ)
    (hu : u ≤ r) (hd : d ≤ η) : D.Enables M e ε d u τ := by
  refine ⟨fun x hx => h.idle x (hx.trans_le hu),?_⟩
  intro Q A k m p hp hq hk h₁ ha he
  exact h.play hp (fun s hs => (hq s hs).trans_le hu) hk h₁ ha
    (fun s hs => (he s hs).trans (mul_le_mul_of_nonneg_right hd (h₁ s hs).1))

end Duo
end Comparison
end STLC3
