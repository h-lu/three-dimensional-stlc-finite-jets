/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

open Scale
namespace Branch
variable (B : Branch D V k)

lemma scaled_slope (C : ℝ) (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0)
    (hl : Leading k (f ∘ D.core) c) (hm : Leading k (g ∘ D.core) e)
    (hc : 0 < c) :
    ∃ S : Space → ℝ, Scaled S C (e/c) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
        g (B.decode (t,a,z)) = S (RayHeight.root (k+1) t,a/t,z/t)*f (B.decode (t,a,z)) := by
  obtain ⟨U,hU,hU₀,he⟩ := Scale.order (ha.comp_of_eq D.inv.regular D.inv.zero) hl
  obtain ⟨W,hW,hW₀,hh⟩ := Scale.order (hb.comp_of_eq D.inv.regular D.inv.zero) hm
  let H := fun p => W p/U p
  have hn : U 0 ≠ 0 := hU₀.trans_ne hc.ne'
  have hH : AnalyticAt ℝ H 0 := hW.fun_div hU hn
  let S := H ∘ B.ψ ∘ Scale.scaled k
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro y hy
    exact (hH.comp_of_eq B.change.regular B.change.zero).comp_of_eq
      (scaled_regular k y hy.1.1) (scaled_zero k y)
  · intro y _
    exact Eventually.of_forall fun p => by simp [S,H,B.change.zero,hU₀,hW₀]
  filter_upwards [B.lift_region C (he.and (hh.and (hU.continuousAt.eventually_ne hn))),
    self_mem_nhdsWithin] with t hp ht a ha z hz
  obtain ⟨⟨hu,hw,hn⟩,_⟩ := hp _ ha _ hz
  let p := B.ψ (enter k (t,a,z))
  change f (B.decode (t,a,z)) = p.1^k * U p at hu
  change g (B.decode (t,a,z)) = p.1^k * W p at hw
  change U p ≠ 0 at hn
  rw [hu,hw]
  simp only [S,Function.comp_apply,← enter_scaled k ht ha.1 z]
  change p.1^k * W p = (W p/U p) * (p.1^k * U p)
  rw [mul_left_comm,div_mul_cancel₀ _ hn]

lemma slope (H : Contact D V k c e) (hm : |e/c| < M) (hc : M < C) :
    ∃ R : Position.Kernel, Position.Strip R (fun _ => 0) (fun t => 2*t) C M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
        rate X j D.Y.Z (B.decode (t,a,z)) =
          Position.row R t (z/t) a * rate X j D.Y.A (B.decode (t,a,z)) := by
  have hv := V.fast
  have hl := H.rise
  obtain ⟨S,hS,he⟩ := B.scaled_slope C (rate_analytic X j D.Y.axis)
    (rate_analytic X j D.Y.height) H.time_speed H.height_rate (by positivity)
  rw [mul_div_mul_left _ _ hv.ne',mul_div_mul_left _ _ (by positivity)] at hS
  have ht : Tendsto (fun t : ℝ => RayHeight.root (k+1) |t|) (𝓝[>] 0) (𝓝 0) := by
    refine ((root_near (Nat.succ_pos k)).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [abs_of_pos ht]
  obtain ⟨R,hR,hh⟩ := hS.strip hm hc (root_func (Nat.succ_pos k)) ht
  refine ⟨R,hR,?_⟩
  filter_upwards [he,hh,self_mem_nhdsWithin] with t he hh ht a ha z hz
  rw [hh _ ha _ hz,abs_of_pos (show 0 < t from ht),he _ ha _ hz]

end Branch
end Twin
end MonotoneChart
end STLC3
