/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale
variable {Ω : Type} {U : Ultrafilter Ω} {ι : Type} [LinearOrder ι] {κ : Type}
  {u v w x y z p q : ι} {M H K A : Value U} {d n : ℕ} {i : κ}
  {Q : ι → Value U} {D : Set κ} {c : κ → Value U}
namespace Tape
variable {B : Tape ι κ (Value U)}

namespace Chart
variable (F : Chart B d u v)
include F


lemma expense_small (h : B.Regular) (hs : ∀ t ∈ Icc u v, B.size t ≲ₐ H)
    (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.σ*H)
    (hm : B.A u v*H ≪ₐ M) (hc : B.ξ ≪ₐ M*B.σ) : along U F.F.cost ≪ₐ M := by
  have hg := (F.load_bound hs hp).mul_left (along U F.F.mass)
  rw [← mul_assoc,F.total] at hg
  have he := ((F.uniform h).width.weak.bounded (along U F.F.e))
  rw [F.pay] at he
  have ht := he.faint (hc.div h.unit.ne')
  rw [← F.pay] at ht
  exact (F.coef.bounded _).faint ((hg.faint hm).add ht)

lemma end_estimate (h : B.Regular) (hA : 0 < B.A u v)
    (he : B.ξ ≪ₐ B.A u v^2*H) (hs : ∀ t ∈ Icc u v, B.size t ≤ H)
    (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.A u v*H)
    (hu : B.Z i u ≲ₐ B.A u v*H) (hv : B.Z i v ≲ₐ B.A u v*H)
    (hh : Side (B.Y i) (fun _ => B.σ*H) u v) : B.Y i v ≲ₐ B.σ*H := by
  have ha := (h.mass _ _ F.le).2.1
  have h₁ := F.expenses h (H := H) (M := B.A u v*H)
    (fun t ht => below (abs_nonneg _) (hs t ht))
    (fun t ht => (hp t ht).trans (ha.mul_right _)) (same _) (by
      rw [sq,mul_right_comm] at he
      exact he.weak.trans (ha.mul_left _))
  have h₂ : along U F.F.mass * (B.σ*H) = B.A u v*H := by
    rw [← mul_assoc,F.total]
  have hg := (F.uniform h).ends (by omega) (F.drives i)
    (by rw [← F.left,F.base i _ (left_mem_Icc.mpr F.le)]; exact hu)
    (by rw [← F.right,F.base i _ (right_mem_Icc.mpr F.le)]; exact hv)
    h₁ (by rw [h₂]) (F.transfer_side hh)
  rw [← F.right,F.second i _ (right_mem_Icc.mpr F.le),← h₂,mul_comm,mul_comm (along U F.F.mass)]
    at hg
  exact hg.cancel fun he => hA.ne' (by rw [← F.total,he,zero_mul])

lemma var_estimate (h : B.Regular)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x ≤ y)
    (hA : B.A u v ≪ₐ K) (hΔ : B.A x y ≪ₐ B.A u v) (he : B.ξ ≪ₐ B.σ*K*H)
    (hs : ∀ t ∈ Icc u v, B.size t ≲ₐ H) (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.σ*H)
    (hz : ∀ t ∈ Icc u v, B.Z i t ≲ₐ K*H) :
    B.Z i y-B.Z i x ≪ₐ K*H := by
  rw [mul_assoc,mul_comm B.σ] at he
  have hc := F.expense_small h hs hp (hA.mul_right _) he
  have hm : along U (F.F.increment (F.τ x) (F.τ y)) ≪ₐ along U F.F.mass := by
    apply Faint.cancel _ h.unit.ne'
    rwa [F.mass x hx y hy hxy,F.total]
  rw [← F.base i _ hx,← F.base i _ hy]
  apply (F.uniform h).variation (by omega) (F.drives i) (F.enters hx) (F.enters hy)
    (F.mono hx hy hxy) hm hc
  intro t ht
  obtain ⟨z,hz',h₁,_⟩ := F.traces ht i
  rw [h₁]
  exact hz _ hz'

end Chart

theorem Charts.endpoint (hc : B.Charts d) (h : B.Regular) : B.EndpointEstimate := by
  intro j u v H huv hA _ he hs hp hu hv hh
  obtain ⟨F⟩ := hc _ _ huv
  exact F.end_estimate h hA he hs hp hu hv hh

theorem Charts.variation (hc : B.Charts d) (h : B.Regular) : B.VariationEstimate := by
  intro j u v x y K H h₁ h₂ h₃ _ _ ha hg he hs hp hz
  obtain ⟨F⟩ := hc _ _ (h₁.trans (h₂.trans h₃))
  exact F.var_estimate h ⟨h₁,h₂.trans h₃⟩ ⟨h₁.trans h₂,h₃⟩ h₂ ha hg he hs hp hz

end Tape
end IntervalChain
end STLC3
