/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveWeight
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

lemma fee_under (hs : S.Charged P i false T) (hd : D.Charged P i false T)
    (hx : D.x ∼ₐ S.x) (hy : D.y ≤ S.y) :
    Under (T*C.l₀ i D) (T*C.l₀ i S) := by
  let t := D.y/S.y
  have ht : 0 < t := div_pos hd.yp hs.yp
  have hu : t ≤ 1 := (div_le_one hs.yp).mpr hy
  have hf : D.y = t*S.y := (div_mul_cancel₀ _ hs.yp.ne').symm
  have hm := mul_pos hs.pos hs.positive
  exact (Under.of_equiv (mul_pos hd.pos hd.positive).le (fee_scaled hx hf C i T)).trans
    (Under.of_le (mul_pos ht hm).le (mul_le_of_le_one_left hm.le hu))

lemma vertical_balance (hs : S.Charged P i false T) (hd : D.Charged P i false T)
    (hx : D.x ∼ₐ S.x) (hy : D.y ≤ S.y) (hp : P.key ≠ 0) (ha : P.Quiet)
    (ho : HasOrder T (priceOrder T)) (hpos : 0 < priceOrder T)
    (hg : P.G S ≍ₐ R) (hg' : P.G D ≍ₐ R) (hr : T*S.x ≪ₐ R) (ht : T*C.l₀ i S ≲ₐ R)
    (h₀ : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R)
    (h₁ : D.Q C - (scalar tiny (P.B i)*P.G D + T*C.l₀ i D) ≪ₐ R)
    (he : P.offset i T S - P.offset i T D ≪ₐ R) :
    S.Descent D P R ∧ (D.nonpositive P R → S.balance P-D.balance P ≪ₐ R →
      T*C.l₀ i S - T*C.l₀ i D ≪ₐ R) := by
  have he' := earlier_sign hs hd.toBasic hx hy hp ha hg.1 hg' ht h₀ h₁
  have hu := fee_under hs hd hx hy
  have hw := balance_step h₀ h₁ he
  by_cases hb : R ≲ₐ T*C.l₀ i S
  · have hw' := fun hh => hs.weight_pos ha hp ho hpos hg hr ⟨ht,hb⟩ h₀ (he' hh)
    constructor
    · intro hh
      refine ⟨he' hh,?_⟩
      obtain ⟨e,he,hl⟩ := (hu.2.scale ht).multiply (scalar_pos.mpr (hw' hh)).le (scalar_size _ _)
      obtain ⟨d,hd,hy⟩ := Slack.of_error hw.reverse
      exact ⟨d+e,hd.add he,by rw [mul_sub] at hy; linarith⟩
    · intro hh hd
      exact (scalar_factor (hw' hh).ne' _).2.faint (hw.reverse.resume hd)
  have hf := smaller hb
  have hd := hf.sub (hu.weak.faint hf)
  have hh := hw.resume (Faint.unit_mul (scalar_size _ _) hd)
  exact ⟨fun h => ⟨he' h,Slack.of_error hh.reverse⟩,fun _ _ => hd⟩

end Spot
end FastSector

end STLC3
