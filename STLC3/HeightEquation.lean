/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateMismatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

namespace Track
variable (D : Track)

/-- When the gap is at most the fee the vertical coordinate is held
fixed. A larger gap permits the equation with the critical slope. -/
def weight := if D.fee < |D.gap| then D.gap⁻¹ else 0

def balance (t : ℝ) := D.F*(deriv D.H t - deriv D.B t)

def adjust (p : Pair) := D.weight * (D.F*(D.rate p - deriv D.B p.1))

def scale (p : Pair) : Pair := (D.F*p.1,p.2)

def rhs (p : Pair) := D.adjust (D.scale p)

lemma adjust_eq (p : Pair) :
    D.adjust p = D.weight * (D.mismatch p + D.balance p.1) := by
  rw [adjust,mismatch,balance,← mul_add,sub_add_sub_cancel]

lemma adjust_bound {p : Pair} {K C : ℝ} (hk : 0 < K) (hc : 0 < C)
    (hf : 0 < D.fee)
    (he : |D.mismatch p| ≤ 2*D.fee+C*|D.diff p|)
    (hd : |D.diff p| ≤ K*|D.gap|) (hb : |D.balance p.1| ≤ K*|D.gap|) :
    |D.adjust p| ≤ 2+C*K+K := by
  rw [adjust_eq,weight]
  split
  next h =>
    rw [abs_mul,abs_inv,inv_mul_le_iff₀ (hf.trans h)]
    apply (abs_add_le _ _).trans
    nlinarith only [hb,he,h,mul_le_mul_of_nonneg_left hd hc.le]
  next => rw [zero_mul,abs_zero]; positivity

lemma error_bound {p : Pair} {K C : ℝ} (hk : 0 < K) (hc : 0 < C)
    (hf : 0 < D.fee)
    (he : |D.mismatch p| ≤ 2*D.fee+C*|D.diff p|)
    (hb : |D.balance p.1| ≤ K*|D.gap|) :
    |D.gap*D.adjust p-D.balance p.1| ≤ (2+K)*D.fee + C*|D.diff p| := by
  rw [adjust_eq,weight]
  split
  next h =>
    rw [mul_inv_cancel_left₀ (abs_pos.mp (hf.trans h)),add_sub_cancel_right]
    nlinarith only [he,mul_pos hk hf]
  next h =>
    rw [zero_mul,mul_zero,zero_sub,abs_neg]
    have hg := mul_le_mul_of_nonneg_left (le_of_not_gt h) hk.le
    nlinarith only [hb,hg,hf,mul_nonneg hc.le (abs_nonneg (D.diff p))]

end Track

namespace Strip
variable (S : Strip V T)
include S

lemma F_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in V, |(T i).F| ≤ C := by
  obtain ⟨C,hC,h⟩ := pack_bounded S.clock_pack
  exact ⟨C,hC,(box_zero V Pair).eventually h⟩

lemma F_pack : Pack V (fun z : β × ℝ => (T z.1).F*z.2) ∧
    Tendsto (fun z : β × ℝ => (T z.1).F*z.2) (box V ℝ) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := S.F_bound
  exact pack_affine ℝ h

lemma scale_pack : Pack V (fun z : β × Pair => (T z.1).scale z.2) ∧
    Tendsto (fun z : β × Pair => (T z.1).scale z.2) (box V Pair) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := S.F_bound
  have hh := ((pack_scalar Pair h).mul (pack_fst V ℝ ℝ)).prod (pack_snd V ℝ ℝ)
  exact ⟨hh,pack_input hh (Eventually.of_forall fun _ => by simp [Track.scale])⟩

lemma scale_limit :
    Tendsto (fun z : β × Pair => (z.1,(T z.1).scale z.2)) (box V Pair) (box V Pair) :=
  tendsto_fst.prodMk S.scale_pack.2

end Strip
end Comparison
end STLC3
