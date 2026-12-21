/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootClock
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

lemma lift_region {P : Space → Prop} (C : ℝ) (hp : ∀ᶠ p in 𝓝 (0:Space), P p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
      let p := B.ψ (enter k (t,a,z))
      P p ∧ 0 < p.1 ∧ 0 < B.g p ∧ t+a = (p.1*B.g p)^(k+1) := by
  have ht := B.change.tends
  filter_upwards [enter_small C k (ht.eventually hp),enter_small C k B.change.right,
    enter_small C k (ht.eventually (B.change.factor.continuousAt.eventually_const_lt
      B.change.positive)),self_mem_nhdsWithin] with t hh hi hg ht a ha z hz
  let p := B.ψ (enter k (t,a,z))
  have h₁ : p.1*B.g p = Scale.radius k (t,a,z) := congrArg Prod.fst (hi _ ha _ hz)
  have hl : 0 < (t,a,z).1 + (t,a,z).2.1 := add_pos_of_pos_of_nonneg ht ha.1
  exact ⟨hh _ ha _ hz,pos_of_mul_pos_left (h₁.trans_gt (radius_pos k hl)) (hg _ ha _ hz).le,
    hg _ ha _ hz,((congrArg (· ^ (k+1)) h₁).trans (radius_pow k hl)).symm⟩

lemma lower (C : ℝ) (ha : AnalyticAt ℝ f 0)
    (hl : Leading k (f ∘ D.core) c) (hc : 0 < c) :
    ∃ m : ℝ, 0 < m ∧ ∀ M : ℝ, m ≤ M → ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
        ((k:ℝ)+1)*RayHeight.root (k+1) t^k ≤ f (B.decode (t,a,z))*M := by
  obtain ⟨U,hU,hU₀,he⟩ := Scale.order (ha.comp_of_eq D.inv.regular D.inv.zero) hl
  let m := ((k:ℝ)+1)*B.g 0^k / c + 1
  have h₀ := B.change.positive
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,hm,?_⟩
  intro M hM
  have hv : ((k:ℝ)+1)*B.g 0^k < U 0*M := by
    rw [hU₀,mul_comm c,← div_lt_iff₀ hc]
    exact lt_of_lt_of_le (lt_add_one _) hM
  have hw := ((B.change.factor.continuousAt.pow k).const_mul ((k:ℝ)+1)).eventually_lt
    (hU.continuousAt.mul_const M) hv
  filter_upwards [B.lift_region C (he.and hw),self_mem_nhdsWithin] with t hh ht a ha z hz
  obtain ⟨⟨he,hb⟩,hp,hg,hr⟩ := hh a ha z hz
  let p := B.ψ (enter k (t,a,z))
  change f (B.decode (t,a,z)) = p.1^k * U p at he
  rw [he]
  exact power_floor k ht ha.1 hp hg hr hb.le

end Branch
end Twin
end MonotoneChart
end STLC3
