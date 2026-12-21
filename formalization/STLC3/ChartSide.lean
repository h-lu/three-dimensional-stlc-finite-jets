/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChartSpeed
public import STLC3.HitsTransfer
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

variable {δ ε l : ℝ} {L : Ω → ℝ}


lemma opposite_units {g h : ℝ → ℝ} {a b x y : ℝ} (hd : δ ≤ 1/16)
    (hg : Good g h δ 1 a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hp : 0 < g x) (hn : 0 < -g y) (hl : h x < g x) (hr : h y < -g y) : False := by
  have ht := neg_pos.mp hn
  have hv : Visible g h 1 x := ⟨hp.ne',by simpa [abs_of_pos hp] using hl.le⟩
  have hw : Visible g h 1 y := ⟨ht.ne,by simpa [abs_of_neg ht] using hr.le⟩
  have he := hg.1.distance hx hy hv hw
  have h₁ : unit (g x) = 1 := by
    rw [unit,Real.norm_eq_abs,abs_of_pos hp,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  have h₂ : unit (g y) = -1 := by
    rw [unit,Real.norm_eq_abs,abs_of_neg ht,smul_eq_mul,inv_neg,neg_mul,
      inv_mul_cancel₀ ht.ne]
  rw [h₁,h₂,Real.norm_eq_abs] at he
  norm_num at he
  linarith

lemma large_side (h : ¬max H 0 ≲ₐ K) (he : M ≲ₐ K) : 0 < H ∧ M < H := by
  have hp : 0 < H := lt_of_not_ge (fun hn => h (by rw [max_eq_right hn]; exact no_size _))
  rw [max_eq_left hp.le] at h
  exact ⟨hp,lt_of_not_ge fun hn => h ((below hp.le hn).trans he)⟩

namespace Chart
variable (F : Chart B d u v)
include F

lemma timed (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hz : z ∈ Icc x y) :
    ∀ᶠ i in U, F.τ z i ∈ Icc (F.τ x i) (F.τ y i) := by
  have hh := Icc_subset_Icc hx.1 hy.2 hz
  exact along_icc.mp ⟨F.mono hx hh hz.1,F.mono hh hy hz.2⟩

lemma local_cost (hm : MonotoneOn Q (Icc u v))
    (hq : ∀ t ∈ Icc u v, 0 < Q t ∧ B.size t ≤ Q t)
    (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.σ*Q t) (hx : x ∈ Icc u v) :
    along U (fun i => F.F.G i (F.τ x i)) ≲ₐ B.σ*Q x := by
  obtain ⟨z,hz,hh⟩ := F.load x hx
  have hz' : z ∈ Icc u v := ⟨hz.1,hz.2.trans hx.2⟩
  have hs := below (hq _ hz').1.le (hm hz' hx hz.2)
  exact hh.take (((below (abs_nonneg _) (hq _ hz').2).trans hs).mul_left _)
    (Dominated.abs_left.mpr ((hp _ hz').trans (hs.mul_left _)))

lemma single_sign {j : κ} (hd : δ ≤ 1/16) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (hg : ∀ᶠ i in U, Good (F.Z j i 1) (F.F.threshold L i) δ 1 (F.τ x i) (F.τ y i))
    (hc : ∀ t ∈ Icc u v, along U (fun i => F.F.threshold L i (F.τ t i)) ≲ₐ Q t) :
    Side (B.Y j) Q x y := by
  by_contra hn
  unfold Side at hn
  push Not at hn
  obtain ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩ := hn
  have hp₀ := Icc_subset_Icc hx.1 hy.2 hp
  have hq₀ := Icc_subset_Icc hx.1 hy.2 hq
  rw [← F.second j p hp₀] at hp'
  rw [← F.second j q hq₀,← along_neg] at hq'
  obtain ⟨hp₁,hp₂⟩ := large_side hp' (hc _ hp₀)
  obtain ⟨hq₁,hq₂⟩ := large_side hq' (hc _ hq₀)
  have he := hg.and ((F.timed hx hy hp).and ((F.timed hx hy hq).and
    ((along_pos.mp hp₁).and ((along_pos.mp hq₁).and
      ((along_lt.mp hp₂).and (along_lt.mp hq₂))))))
  obtain ⟨i,hi,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.exists
  exact opposite_units hd hi h₁ h₂ h₃ h₄ h₅ h₆

lemma sides (h : B.Regular) (hd : δ ≤ 1/16) (ht : Sample.Budget (d+1) δ n)
    (hm : MonotoneOn Q (Icc u v))
    (hq : ∀ t ∈ Icc u v, 0 < Q t ∧ B.size t ≤ Q t)
    (he : ∀ x ∈ Icc u v, B.ξ ≪ₐ B.σ^2*Q x)
    (hp : ∀ t ∈ Icc u v, B.P t ≲ₐ B.σ*Q t) (j : κ) :
    Hits (Icc u v) n (Side (B.Y j) (fun x => B.σ*Q x)) := by
  obtain ⟨l,hl,hg⟩ := ht.weak (F.uniform h) (F.next j)
  intro Y hy
  obtain ⟨k,hk,hh⟩ := hits_transfer F.left F.right F.mono hg Y hy
  refine ⟨k,hk,F.single_sign hd (hy _ hk).1 (hy _ hk).2 hh ?_⟩
  intro t ht'
  have ha := F.local_cost hm hq hp ht'
  have hb := he t ht'
  rw [sq,mul_right_comm] at hb
  unfold Sample.threshold
  rw [along_add,along_div,F.pay]
  apply Dominated.add _ (hb.weak.div h.unit.ne')
  have hu := (scalar_unit U hl).mul_left (B.σ * Q t)
  rw [mul_one] at hu
  exact Dominated.div (ha.trans hu) (scalar_pos.mpr hl).ne'

end Chart

theorem Charts.sides (hc : B.Charts d) (h : B.Regular) (hd : δ ≤ 1/16)
    (ht : Sample.Budget (d+1) δ n) : B.SideEstimate n := by
  intro a b Q hab hm hq he hp j
  obtain ⟨F⟩ := hc a b hab
  exact F.sides h hd ht hm hq he hp j

end Tape
end IntervalChain
end STLC3
