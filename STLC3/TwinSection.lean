/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinBranch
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

lemma hit {p : Space} (hh : Scale.change k B.g p = enter k w) (hr : 0 < w.1+w.2.1)
    (hc : D.Y.T (state D k p) = p.1 ∧ D.Y.A (state D k p) = p.1^k*p.2.1 ∧
      D.Y.Z (state D k p) = p.1^k*p.2.2)
    (he : total D V (state D k p) = (p.1*B.g p)^(k+1))
    (hg : 0 < B.g p) :
    0 < p.1 ∧ (coords D V).read (state D k p) = w := by
  have h₁ : p.1*B.g p = Scale.radius k w := congrArg Prod.fst hh
  have hp := pos_of_mul_pos_left (h₁.trans_gt (radius_pos k hr)) hg.le
  have h₂ : (B.g p^k)⁻¹ * p.2.1 = w.1 / Scale.radius k w^k :=
    congrArg (fun u : Space => u.2.1) hh
  have h₃ : (B.g p^k)⁻¹ * p.2.2 = w.2.2 / Scale.radius k w^k :=
    congrArg (fun u : Space => u.2.2) hh
  have hx (a t : ℝ) (h : (B.g p^k)⁻¹*t = a / Scale.radius k w^k) : p.1^k*t = a := by
    rw [← h₁,mul_pow] at h
    field_simp at h
    rwa [mul_comm]
  have ht := hc.2.1.trans (hx _ _ h₂)
  have hz := hc.2.2.trans (hx _ _ h₃)
  rw [h₁,radius_pow k hr,total,ht] at he
  exact ⟨hp,Prod.ext ht (Prod.ext (add_left_cancel he) hz)⟩

lemma regular : ∀ᶠ u in 𝓝 (0:Space), ∀ w : Space, enter k w = u → 0 < w.1+w.2.1 →
    0 < D.Y.T (B.decode w) ∧ Section (coords D V) B.decode w := by
  have ht := B.change.tends
  filter_upwards [B.change.right,ht.eventually B.root,ht.eventually B.local_back,
    ht.eventually (state_coords D k),ht.eventually (B.change.factor.continuousAt.eventually_const_lt
      B.change.positive),B.change.regular.eventually_analyticAt,
    ht.eventually (state_analytic D k).eventually_analyticAt] with u hi he hl hc hg hu hs w hw hr
  subst u
  obtain ⟨hp,hh⟩ := B.hit hi hr hc he hg
  exact ⟨hc.1.trans_gt hp,hh,(hs.comp hu).comp (enter_regular k hr),hl hp⟩

lemma sections (C : ℝ) : OnStrip C (fun w =>
    0 < D.Y.T (B.decode w) ∧ Section (coords D V) B.decode w) := by
  unfold OnStrip
  filter_upwards [enter_small C k B.regular,self_mem_nhdsWithin] with t ht hp a ha z hz
  exact ht _ ha _ hz _ rfl (add_pos_of_pos_of_nonneg hp ha.1)

lemma small (C ε : ℝ) (hε : 0 < ε) :
    OnStrip C (fun w => ‖B.decode w‖ < ε) := by
  have ht := (state_near D k).comp B.change.tends
  have hh : ∀ᶠ p in 𝓝 (0:Space), ‖state D k (B.ψ p)‖ < ε := by
    filter_upwards [ht.eventually (ball_mem_nhds (0:State) hε)] with p he
    rwa [dist_zero_right] at he
  exact enter_small C k hh

end Branch
end Twin
end MonotoneChart
end STLC3
