/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}


lemma side_bound (S : Spot) (P : Pattern C) (i : Label m) :
    S.sideSlope P i ≲ₐ P.G S := (scalar_size _ _).bounded _

lemma side_order (h : S.Basic) (hp : P.key ≠ 0) (hb : 1 < P.b)
    (he : Slack 0 (-(S.sideSlope P j-S.sideSlope P i)) (P.G S)) : P.B j ≤ P.B i := by
  by_contra! hh
  let q := ((P.b:ℝ)-1)*P.B j-((P.b:ℝ)-1)*P.B i
  have hq : 0 < q := sub_pos.mpr (mul_lt_mul_of_pos_left hh
    (sub_pos.mpr (show (1:ℝ) < P.b by exact_mod_cast hb)))
  have hu := he.reverse
  rw [neg_neg,neg_zero,sideSlope,sideSlope,← sub_mul] at hu
  have hg := P.positive hp h
  have hx := mul_pos (scalar_pos.mpr hq) hg
  exact unit_of_ne hg.ne' ((scalar_factor hq.ne' _).2.faint (hu.small hx.le (no_cost _) (same _)))

end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {σ t' d₁ d₂ M U : Value tiny}

lemma Tests.vert_lead (ht : f.Tests j j' σ d₁ (t'*d₂)) (A : f.Scene b α μ R k)
    (hj : f.Live j) (hj' : f.Live j') (e : j < j')
    (hs : σ ≪ₐ 1) (he : t' ∼ₐ -1) (hx : d₁ ≪ₐ 1) (hy : d₂ ≪ₐ 1)
    (hp : f.slotCharge j*d₁ ≲ₐ M) (hq : f.slotCharge j'*d₂ ≲ₐ M)
    (hg : d₂*f.interim j j' ≪ₐ M)
    (hw : d₁*d₂*f.twist j j'-U ≪ₐ M) (hu : U ≲ₐ M) : Slack 0 (-U) M := by
  have hh := Dominated.neg_right.mp he.upper
  have hf := ht.vertical A hj hj' e hs hx (Faint.unit_mul hh hy) hp
    (by rw [mul_left_comm]; exact hh.unit_mul hq) (by
      rw [mul_assoc]; exact hh.unit_mul hg.weak)
  rw [mul_left_comm d₁,mul_assoc t'] at hf
  have ht' := Faint.neg_right.mp he.error
  have hv := ht'.mul hu
  rw [one_mul,sub_mul,neg_mul,one_mul] at hv
  exact hf.trans (Slack.of_error ((hw.scaled_sub hh).step hv))

end Hierarchy.Family

end STLC3
