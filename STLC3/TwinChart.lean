/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinSlope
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

theorem chart (H : Contact D V k c e) (hc : |e/c| < C) :
    ∃ G : Chart X i j, G.Y = coords D V ∧ G.I = B.decode ∧ G.C = C := by
  obtain ⟨M,hM,hM'⟩ := exists_between hc
  obtain ⟨K,hK,he⟩ := B.slope H hM hM'
  have h₁ := D.fast
  have h₂ := V.fast
  have h₃ := H.rise
  obtain ⟨v,hv,hh⟩ := B.lower C (rate_analytic X i V.Y.axis) H.axis_speed (by positivity)
  obtain ⟨u,hu,hf⟩ := B.lower C (rate_analytic X j D.Y.axis) H.time_speed (by positivity)
  let L := max v u
  have hp : 0 < L := hv.trans_le (le_max_left ..)
  refine ⟨⟨coords D V,B.decode,K,C,M,clock k L,hK,D.axis,D.level,V.axis,B.definable,
    B.small C,clock_small k L,?_,?_⟩,rfl,rfl,rfl⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact clock_pos k hp ht
  filter_upwards [B.sections C,hh L (le_max_left ..),hf L (le_max_right ..),he,
    self_mem_nhdsWithin] with t hs ha hb he ht a hu z hz
  have h₄ := clock_bound ht hp (ha _ hu _ hz)
  have h₅ := clock_bound ht hp (hb _ hu _ hz)
  exact ⟨(hs _ hu _ hz).2,h₄.1,h₅.1,he _ hu _ hz,h₄.2.1,h₅.2.1,h₅.2.2⟩

end Branch
end Twin
end MonotoneChart
end STLC3
