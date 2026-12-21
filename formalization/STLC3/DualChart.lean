/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DualBox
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

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

namespace DualBox
variable (B : DualBox X i j F)

lemma bounds : ∀ᶠ w in 𝓝 (0:Space), 1/2 < rate X i B.Y.A (B.I w) ∧
    1/2 < rate X j B.Y.T (B.I w) := by
  refine B.inv.tends.eventually (p := fun x => 1/2 < rate X i B.Y.A x ∧ 1/2 < rate X j B.Y.T x) ?_
  exact ((rate_analytic X i B.Y.axis).continuousAt.eventually_const_lt
    (by rw [B.axis_rate]; norm_num)).and
    ((rate_analytic X j B.Y.time).continuousAt.eventually_const_lt
      (by rw [B.time_rate]; norm_num))

lemma chart (hc : 1 < C) :
    ∃ G : Chart X i j, G.Y = B.Y ∧ G.I = B.I ∧ G.C = C := by
  obtain ⟨k,hk,he⟩ := B.strip hc
  have hv : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) :=
    by
      have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using! (tendsto_const_nhds (x := (2:ℝ))).mul ht
  refine ⟨⟨B.Y,B.I,k,C,1,fun t => 2*t,hk,B.hold_t,B.hold_z,B.hold_a,
    B.inv.tame,B.inv.small C,hv,?_,?_⟩,rfl,rfl,rfl⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos zero_lt_two ht
  filter_upwards [he,onStrip C B.bounds,onStrip C B.inv.sections,self_mem_nhdsWithin]
    with t he hb hs ht a ha z hz
  obtain ⟨h₁,h₂⟩ := hb _ ha _ hz
  change 0 < t at ht
  have hd : 0 < rate X j B.Y.T (B.I (t,a,z)) := by linarith
  refine ⟨hs _ ha _ hz,by linarith,hd,?_,?_,?_,2,?_,by linarith⟩
  · rw [he _ ha _ hz,slope,div_mul_cancel₀ _ hd.ne']
  · linarith [mul_lt_mul_of_pos_right h₁ ht]
  · linarith [mul_lt_mul_of_pos_right h₂ ht]
  simpa using (hasDerivAt_id' t).const_mul (2:ℝ)

def Tests (A H : ℝ → ℝ) (C : ℝ) :=
  Lane A ∧ FiniteGerm H ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    |H t| ≤ C ∧ B.slope (t,A t,Singular.height H t) < speed H t

theorem supply (hc : 1 < C) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ A H, B.Tests A H C →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ z : ℝ, |z| ≤ C*t ∧ z < Singular.height H t ∧
        B.I (t,A t,z) ∈ P.sets τ := by
  obtain ⟨G,hy,hi,hc'⟩ := B.chart hc
  obtain ⟨P,hp⟩ := G.sources
  refine ⟨P,?_⟩
  filter_upwards [hp] with τ hh A H h
  have hv : G.Test A H := by
    refine ⟨h.1.known,h.2.1,?_⟩
    filter_upwards [h.1.inside,h.2.2,G.rates,self_mem_nhdsWithin] with t ha hs hr ht
    change 0 < t at ht
    have hb : |Singular.height H t| ≤ G.C*t := by
      rw [Singular.height,abs_mul,abs_of_pos ht,mul_comm,hc']
      exact mul_le_mul_of_nonneg_right hs.1 ht.le
    have hr' := hr _ ha _ hb
    have he := hr'.slope
    have hu := hr'.time
    rw [hy,hi,Singular.height,mul_div_cancel_left₀ _ ht.ne'] at he
    rw [hy,hi] at hu
    have hv : B.slope (t,A t,Singular.height H t) = Position.row G.k t (H t) (A t) :=
      (div_eq_iff hu.ne').mpr he
    rw [hc',← hv]
    exact ⟨ha,abs_le.mp hs.1,hs.2⟩
  simpa only [Chart.Reaches,hc',hi] using hh _ _ hv

end DualBox
end MonotoneChart
end STLC3
