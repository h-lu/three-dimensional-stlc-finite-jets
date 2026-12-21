/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileHit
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

variable {L N P R : Move} {d d' η' : ℝ} {x' y' z p q : State} {Z : Axis}

def Combines (L N R : Move) (t : ℝ) (e : State) (ε r : ℝ) :=
  ∀ {x p q y : State} {m : ℝ}, ‖x‖ ≤ r → ‖p‖ ≤ r → ‖q‖ ≤ r →
    Hit L t e (ε/4) 0 x p → Hit N t e (ε/4) m p q → Hit L t e (ε/4) 0 q y →
      Hit (R.many 3) t e ε m x y

theorem joins (hL : L.Bound X Z 0 C r) (hN : N.Bound X Z 0 C r)
    (hl : ∀ z, L z → R z) (hn : ∀ z, N z → R z) (e : State) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Combines L N R t e ε (r/3) := by
  have hp : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_const.mul continuous_id : Continuous (fun t : ℝ => C*t)).continuousAt.tendsto :
        Tendsto (fun t : ℝ => C*t) (𝓝[>] (0:ℝ)) (𝓝 (C*0)))
  have hs (a : ℝ) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), C*t*(a+‖e‖) ≤ a := by
    have hh := hp.mul_const (a+‖e‖)
    rw [zero_mul] at hh
    exact hh.eventually (ge_mem_nhds ha)
  have hr := hL.rad
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds hr),hp.eventually (ge_mem_nhds (show 0 < r/3 by linarith)),
    hs (ε/4) (by linarith),hs (2*(ε/4)) (by linarith)] with t ht ht' hc h₁ h₂
  have ht₀ : t ∈ Icc 0 r := ⟨le_of_lt ht,ht'⟩
  intro x p q y m hx hP hQ h H h'
  obtain ⟨p',hp',d,hd,_,hd'⟩ := h
  have hb : ‖p'‖ ≤ r/3+C*t := by
    linarith only [hx,norm_le_norm_sub_add p' x,hL.dist ht₀ (by linarith) hp']
  obtain ⟨q',hq',hu,d',hd₁,hm,he⟩ := H.replay hN ht₀ (by linarith) (by linarith) hd hd'
    le_rfl (by linarith) h₁
  obtain ⟨y',hy',_,d'',hd₂,_,he'⟩ := h'.replay hL ht₀ (by linarith) (by linarith)
    (add_nonneg hd hd₁) he (by linarith) (by linarith) h₂
  rw [show 2*(2*(ε/4)) = ε by ring] at he'
  exact ⟨y',⟨p',hl _ hp',q',hn _ hq',y',hl _ hy',rfl⟩,_,by positivity,by linarith,he'⟩

theorem Duo.join {D : Duo X} (hl : ∀ z, D.test plain z → R z) (hn : ∀ z, D.test M z → R z)
    (e : State) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Combines (D.test plain) (D.test M) R t e ε r := by
  obtain ⟨A,u,hL⟩ := D.bound plain 0
  obtain ⟨B,v,hN⟩ := D.bound M 0
  have hp := lt_min hL.rad hN.rad
  exact ⟨_,div_pos hp (by norm_num : (0:ℝ) < 3),
    joins (hL.mono le_rfl (le_max_left A B) hp (min_le_left _ _))
      (hN.mono le_rfl (le_max_right A B) hp (min_le_right _ _)) hl hn e hε⟩

end Comparison
end STLC3
