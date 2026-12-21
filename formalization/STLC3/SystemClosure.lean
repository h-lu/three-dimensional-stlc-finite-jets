/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowSlotCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System
open Transport
variable {m d : ℕ} {X : System m}

/-- A cutoff shared by every ordered pair of vertices of the original
system, before any charts or optimizing words have been chosen. -/
def Cutoff (X : System m) (d : ℕ) :=
  ∃ c : Fin (d+1) → State → ℝ, (∀ j, AnalyticAt ℝ (c j) 0) ∧
    ∀ᶠ x in 𝓝 (0:State), ∀ i j, Transport.Closure (X.vertex i) (X.vertex j) d c x

theorem cutoff (X : System m) : ∃ d, X.Cutoff d :=
  Transport.common_order X.vertex (fun _ => X.velocity_analytic _)

theorem Cutoff.uniform (h : X.Cutoff d) {R : ℝ} (hr : 1 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 (0:State),
      ∀ i j (s t : ℝ), |s| ≤ R → ∀ (φ : State → State) (J Y : Field),
      AnalyticAt ℝ J (φ x) → AnalyticAt ℝ Y (φ x) →
      Relates φ x (s • X.vertex i) J → Relates φ x (t • X.vertex j) Y →
      ∃ c : Fin (d+1) → ℝ, (∀ k, |c k| ≤ L) ∧
        ad J Y (d+3) (φ x) = ∑ k, c k • ad J Y (k.val+2) (φ x) := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨q,hq⟩ := Finite.bddAbove_range (fun j => |c j 0|)
  let K := max 1 (q+1)
  have hk : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  have hd : ∀ᶠ x in 𝓝 (0:State), ∀ j, |c j x| ≤ K := by
    apply eventually_all.mpr
    intro i
    exact ((hc i).continuousAt.abs.eventually (gt_mem_nhds
      (((hq (mem_range_self i)).trans_lt (lt_add_one q)).trans_le
        (show q+1 ≤ K from le_max_right ..)))).mono fun _ h' => h'.le
  have hv : ∀ᶠ x in 𝓝 (0:State), ∀ i, AnalyticAt ℝ (X.vertex i) x :=
    eventually_all.mpr fun i => (show AnalyticAt ℝ (X.vertex i) 0 from
      X.velocity_analytic _).eventually_analyticAt
  refine ⟨R^(d+1)*K,by positivity,?_⟩
  filter_upwards [hd,he,hv] with x hx hh hv
  intro i j s t hs φ J Y hj hy hre hrv
  refine ⟨scaled c x s,?_,(hh i j).transport (hv i) (hv j) hj hy hre hrv⟩
  intro k
  rw [scaled,abs_mul,abs_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hs _).trans
    (pow_le_pow_right₀ hr (Nat.sub_le ..))) (hx k) (abs_nonneg _) (by positivity)

end System
end STLC3
