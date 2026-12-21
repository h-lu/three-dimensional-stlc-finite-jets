/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileStep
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


lemma q_scale (hx : D.x ∼ₐ S.x) (h : D.y = b*S.y) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hg : P.G S ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R)
    (hs : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R)
    (hd : D.Q C - (scalar tiny (P.B i)*P.G D + T*C.l₀ i D) ≪ₐ R) :
    D.Q C - (b^P.b*S.Q C+(b-b^P.b)*(T*C.l₀ i S)) ≪ₐ R := by
  have hv := below hb hu
  have hw := below (pow_nonneg hb P.b) (pow_le_one₀ hb hu)
  have hl := (fee_scaled hx h C i T).sub_small (hv.unit_mul ht)
  have hf := (profile_scaled hx h P).sub_small (hw.unit_mul hg)
  convert ((hd.add (hf.scaled_sub (scalar_size _ (P.B i)))).add hl).sub (hs.scaled_sub hw)
    using 1
  ring

lemma earlier_sign (hs : S.Charged P i false T) (hd : D.Basic)
    (hx : D.x ∼ₐ S.x) (hy : D.y ≤ S.y) (hp : P.key ≠ 0) (ha : P.Quiet)
    (hg : P.G S ≲ₐ R) (hg' : P.G D ≍ₐ R) (ht : T*C.l₀ i S ≲ₐ R)
    (h₀ : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R)
    (h₁ : D.Q C - (scalar tiny (P.B i)*P.G D + T*C.l₀ i D) ≪ₐ R)
    (he : D.nonpositive P R) : S.nonpositive P R := by
  intro hn
  let t := D.y/S.y
  have ht' : 0 < t := div_pos hd.yp hs.yp
  have hu : t ≤ 1 := (div_le_one hs.yp).mpr hy
  have hf : D.y = t*S.y := (div_mul_cancel₀ _ hs.yp.ne').symm
  have hh := q_scale hx hf ht'.le hu hg ht h₀ h₁
  have heq := profile_scaled hx hf P
  have hb : 1 ≲ₐ t^P.b := by
    apply Dominated.cancel _ (P.positive hp hs.toBasic).ne'
    rw [one_mul]
    exact (hg.trans hg'.2).trans heq.upper
  have hw : t^P.b ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht'.le hu
      (show 1 ≤ P.b from ha.degree hs.valid hp)
  apply Slack.cancel (a := t^P.b) _ (pow_pos ht' _) hb
  rw [mul_zero]
  exact ((Slack.of_error hh.reverse).trans (he hn)).drop
    (mul_nonneg (sub_nonneg.mpr hw) (mul_pos hs.pos hs.positive).le)

end Spot
end FastSector

end STLC3
