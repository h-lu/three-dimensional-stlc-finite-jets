/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordCone
public import STLC3.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Asymptotics
namespace System
variable {m n k : ℕ} {X Y : System m} {E : Type*}

lemma run_solves_zero (B : X.Region) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : Word m E} {x : E}, w.Positive x → w.time x ≤ δ →
      ∃ q : ℝ → State, X.Solves (w.play x).val 0 (w.time x) q ∧
        q (w.time x) = X.run w x 0 ∧ ∀ s ∈ Icc 0 (w.time x), ‖q s‖ ≤ B.r := by
  obtain ⟨d,hd,he⟩ := run_solves (E := E) B
  refine ⟨min d (d/B.M),lt_min hd (div_pos hd B.Mpos),?_⟩
  intro w x hn ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  exact he hn h₁ (by rw [norm_zero,zero_add,mul_comm]; exact (le_div_iff₀ B.Mpos).mp h₂)

/-- For arbitrary length and nonnegative durations, changing the system
while retaining its n-jet changes the endpoint by O(time^(n+2)). -/
theorem SameJet.run_bound (h : X.SameJet Y n) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {w : Word m E} {x : E}, w.Positive x → w.time x ≤ δ →
      ‖Y.run w x 0 - X.run w x 0‖ ≤ C * (w.time x)^(n+2) := by
  let A := X.region
  let B := Y.region
  obtain ⟨d,hd,ha⟩ := run_solves_zero (E := E) A
  obtain ⟨r,hr,hb⟩ := run_solves_zero (E := E) B
  obtain ⟨C,ρ,hC,hρ,hvel⟩ := h.velocity_bound
  have hsa : 0 < min A.r (min B.r ρ) := lt_min A.rpos (lt_min B.rpos hρ)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ContinuousAt (fun t => A.M*t) 0 by fun_prop).tendsto.eventually_lt_const
      (show A.M*0 < min A.r (min B.r ρ) by simpa using hsa))
  have hm := A.Mpos
  refine ⟨2*C*A.M^(n+1),min d (min r (min (δ/2) (B.horizon/2))),by positivity,
    lt_min hd (lt_min hr (lt_min (half_pos hδ) (half_pos B.horizon_pos))),?_⟩
  intro w x hn ht
  let t := w.time x
  have ht₀ : 0 ≤ t := hn.time_nonneg
  obtain ⟨ht₁,ht'⟩ := le_min_iff.mp ht
  obtain ⟨ht₂,ht''⟩ := le_min_iff.mp ht'
  obtain ⟨ht₃,ht₄⟩ := le_min_iff.mp ht''
  obtain ⟨p,hp,hpe,_⟩ := ha hn ht₁
  obtain ⟨q,hq,hqe,hqB⟩ := hb hn ht₂
  have hu := (w.play x).admissible t
  have hsize := hδ' t (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht₀]
                          exact ht₃.trans_lt (half_lt_self hδ))
  obtain ⟨h₁,h'⟩ := lt_min_iff.mp hsize
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h'
  have hpb (s) (hs : s ∈ Icc 0 t) : ‖p s‖ ≤ A.M*t :=
    (hp.from_zero A hu h₁ hs).trans (mul_le_mul_of_nonneg_left hs.2 hm.le)
  have hD : 0 ≤ C*(A.M*t)^(n+1) := by positivity
  have hc := hq.compare hp B hu (B.short_lip (ht₄.trans_lt (half_lt_self B.horizon_pos)))
    hqB (fun s hs => (hpb s hs).trans h₂.le) hD
    (fun s hs => (hvel _ ((hpb s hs).trans h₃.le) _ ((w.play x).cube s)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpb s hs) _) hC.le))
    (left_mem_Icc.mpr ht₀) (right_mem_Icc.mpr ht₀)
  rw [hq.initial,hp.initial,sub_self,norm_zero,zero_add] at hc
  rw [← hqe,← hpe]
  refine hc.trans_eq ?_
  rw [mul_pow,pow_succ _ (n+1)]
  unfold t
  ring

theorem SameJet.arc_error (h : X.SameJet Y n) {w : Word m ℝ} (hw : w.Arc) :
    (fun s => Y.run w s 0 - X.run w s 0) =O[𝓝[>] (0:ℝ)] (fun s => s^(n+1)) := by
  obtain ⟨C,δ,hC,hδ,he⟩ := h.run_bound (E := ℝ)
  obtain ⟨D,hD,hd⟩ := hw.linear_time
  have ht := (show ContinuousAt (fun s : ℝ => D*s) 0 by fun_prop).tendsto.eventually_le_const
    (show D*0 < δ by simpa)
  apply IsBigO.of_bound (C*D^(n+2))
  filter_upwards [hw.positive,hd,ht.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT one_pos]
    with s hn hs ht' h₀
  rw [Real.norm_of_nonneg (pow_pos h₀.1 (n+1)).le]
  refine (he hn (hs.trans ht')).trans ?_
  have hm := pow_le_pow_left₀ hn.time_nonneg hs (n+2)
  rw [mul_pow] at hm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h₀.1.le h₀.2.le (Nat.le_succ _)) (by positivity))) hC.le

theorem SameJet.atOrder (h : X.SameJet Y n) (hk : k ≤ n) {v : State}
    (hv : X.AtOrder k v) : Y.AtOrder k v := by
  obtain ⟨w,hw,hh⟩ := hv
  refine ⟨w,hw,(Leading.iff_remainder (Y.run0_analytic hw.based)).mpr ?_⟩
  simpa only [sub_add_sub_cancel] using ((h.mono hk).arc_error hw).add hh.remainder

end System
end STLC3
