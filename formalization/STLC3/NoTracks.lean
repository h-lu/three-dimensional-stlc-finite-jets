/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CloseTracks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

open Study Study.ContactSequence

/-- The separation order is fixed before the approximation index,
time and two concrete test paths. -/
theorem no_tracks [FiniteDimensional ℝ E] (H : ContactSequence A')
    (ha : A'.Valid X) (hc : A'.Divided) (ho : A'.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hd : A'.dir = direction a)
    (hn : Distinct X (T A'.frame a)) (hm : U.Valid X A'.frame.Z) (hb : B.Uses U) :
    ∃ α : ℝ, 0 < α ∧ ∀ D k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ P, Thin A'.frame α P → Agreement A' (H.U i) P n →
      HasTrack X A'.frame a false P B t D k n → ¬HasTrack X A'.frame a true P B t D k n := by
  obtain ⟨α,hα,hns⟩ := no_sweep hn
  obtain ⟨j,hj⟩ := Pack.crossing_gap H ha hc ho hX hfail (by rw [hd]; exact direction_ne a)
    (hm.seq hm) (hb.seq hb)
  obtain ⟨δ,hδ,hb⟩ := B.stable
  refine ⟨α,hα,fun D k => ?_⟩
  have ht : Tendsto (fun n : ℕ => n+2) atTop atTop := tendsto_add_atTop_nat 2
  filter_upwards [ht.eventually (hns (D+2+1) k),eventually_ge_atTop j] with n hn nj
  filter_upwards [hj] with i hi
  filter_upwards [hi,hb,replay_radius X A'.frame (B.seq B)] with t hi hb hr
  obtain ⟨ρ,hρ⟩ := hr
  intro P hp he hq hs
  have hr' := hρ.shrink (lt_min hδ hρ.size) (min_le_right _ _)
  have hh := hq.cheap hs hd he (hn P hp t hρ.time) (hb.mono (min_le_left _ _)) hr'
  obtain ⟨y,hy,⟨l,hl,e,hw,hm⟩,hu⟩ := (hi.and (hh.and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT one_pos))).exists
  exact (hy l hl e hw).not_ge (hm.trans (pow_le_pow_of_le_one hu.1.le hu.2.le nj))

end Cut
end System
end STLC3
