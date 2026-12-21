/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChordTest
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

variable {γ c σ τ D : ℝ} {d : ℕ} {B : X.Region} {P : Axis}

variable {κ Δ α β μ l₀ ρ : ℝ}

def StrictStep (H : ContactSequence A) (n : ℕ) (r ε Δ : ℝ) :=
  0 < A.outward (H.U n) ε r Δ ∨ 0 < A.flip.outward (fun x => -H.D n x) ε r Δ

lemma short_limits (B : X.Region) (A : Study) (ha : A.Range X R μ b ρ)
    (hγ : 0 < γ) (C : ℝ) :
    ∃ κ η : ℝ, 0 < κ ∧ κ ≤ 1 ∧ (C+(‖A.frame.Z‖+1)*B.K)*κ < γ/2 ∧
      0 < η ∧ η ≤ ρ ∧ A.timeCost μ*η < κ := by
  have hi (m : ℝ) : Tendsto (fun r : ℝ => m*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul m
  obtain ⟨κ,hk,hk'⟩ := (((hi (C+(‖A.frame.Z‖+1)*B.K)).eventually_lt_const
    (half_pos hγ)).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨η,he,he'⟩ := (((hi (A.timeCost μ)).eventually_lt_const hk'.1).and
    (Ioo_mem_nhdsGT ha.radius)).exists
  exact ⟨κ,η,hk'.1,hk'.2.le,hk,he'.1,he'.2.le,he⟩

/-- Appendix E, the step estimate for both tests, uniform over all
test parameters below a fixed threshold. The outer radius may still
have a threshold depending on the index of the cut. -/
theorem step (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hg : Generic A.frame X a)
    (hn : Distinct X (T A.frame a)) :
    ∃ k : ℕ, ∃ η : ℝ, 0 < k ∧ 0 < η ∧ ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ ε ∈ Icc 0 η, ∀ Δ ∈ Ioc (0:ℝ) 1, StrictStep H n r ε Δ → r^k < Δ := by
  obtain ⟨R,μ,b,ρ,hw⟩ := ha.range
  obtain ⟨d,γ,C,_,hγ,hC,hs⟩ := step_support H ha hc hd ho hX hfail hg hn hw.cone_nonneg
  let B := X.region
  obtain ⟨κ,η,_,hv,hk,hη,hη',hμ⟩ := short_limits B A hw hγ.1 C
  refine ⟨d+2,η,Nat.succ_pos _,hη,?_⟩
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := hi.const_mul (narrowCost A + A.cone R + B.M)
  have hl := hi.const_mul 4
  have hj := (hi.const_mul 2).const_add (A.timeCost μ*η)
  rw [mul_zero] at he hl
  rw [mul_zero,add_zero] at hj
  filter_upwards [hs,slope_gap H ha hc (d+1),H.gap_small ha hc (d+2)] with n hs hp hq
  have hb := (graph_limit A.frame a (H.puiseuxU n)).norm.add
    ((powers (Nat.succ_pos d)).mono_right nhdsWithin_le_nhds)
  rw [norm_zero,add_zero] at hb
  have hu := (slope_U H n).abs
  rw [abs_zero] at hu
  filter_upwards [hs,hp,hq,(taylor_upper H n).uniform d one_pos,
    (taylor_lower H n).uniform d one_pos,small_U H n,hu.eventually_le_const one_pos,
    hb.eventually_lt_const B.rpos,he.eventually_le_const one_pos,
    hl.eventually_le_const hw.radius,hj.eventually_le_const hμ,Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show 0 < γ/4 by linarith only [hγ.1])] with r hs hp hq ht ht' ha' hb'
      hb he hl hj hr hr'
  intro ε hε Δ hΔ hg'
  by_contra! hΔ'
  have hε' : ε ∈ Icc 0 ρ := ⟨hε.1,hε.2.trans hη'⟩
  have hj' := (add_le_add_left (mul_le_mul_of_nonneg_left hε.2 hw.time_pos.le)
    (2*r)).trans hj
  change ‖graph A.frame a (H.U n) r‖+r^(d+1) < B.r at hb
  rw [pow_succ] at hb hp
  rcases hg' with h|h
  · have h₁ := (short_chord A hγ hr hr'.2.le ha' hb'
      (f := H.U n) (by rw [sub_self,abs_zero]; exact (pow_pos hr.1 _).le)
      (by rw [sub_self,abs_zero]; exact (mul_pos (pow_pos hr.1 _) hr.1).le)
      ht hΔ.1 hΔ').1
    exact (h₁.no_gain hd hr.1 hΔ.1 hΔ' hw hs hC hb hk he hv hl hε' hΔ.2 hj').not_gt h
  have hm : |H.D n r-H.U n r| ≤ r^(d+2) := by
    rw [abs_sub_comm,abs_of_nonneg (by rw [H.gap]; exact
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr.1 _)).le)]
    exact hq.le
  have h₂ := (short_chord A hγ hr hr'.2.le ha' hb' hm hp ht' hΔ.1 hΔ').2
  rw [outward,value_flip] at h
  exact (h₂.no_gain hd hr.1 hΔ.1 hΔ' hw hs hC hb hk he hv hl hε' hΔ.2 hj').not_gt h

end Cut
end System
end STLC3
