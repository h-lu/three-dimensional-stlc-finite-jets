/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Families
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


abbrev Axis := State →L[ℝ] ℝ

namespace Leading
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ} {f : ℝ → E} {v : E}

lemma map (h : Leading k f v) (L : E →L[ℝ] H) :
    Leading k (fun s => L (f s)) (L v) :=
  h.clm (A := fun _ => L) analyticAt_const

lemma value (h : Leading 0 f v) : f 0 = v := by
  obtain ⟨g,_,rfl,he⟩ := h
  simpa using he.self_of_nhds

lemma positive (h : Leading k f v) (hv : v ≠ 0) (hf : f 0 = 0) : 0 < k := by
  cases k with
  | zero => exact (hv (h.value.symm.trans hf)).elim
  | succ => exact Nat.succ_pos _

lemma of_analytic (hf : AnalyticAt ℝ f 0) : Leading 0 f (f 0) :=
  ⟨_,hf,rfl,by simp⟩

lemma id : Leading 1 (fun t : ℝ => t) 1 := of_deriv analyticAt_id rfl (hasDerivAt_id' _)

lemma pow (k : ℕ) (c : ℝ) : Leading k (fun t : ℝ => c*t^k) c :=
  ⟨fun _ => c,analyticAt_const,rfl,by simp [mul_comm]⟩

end Leading

namespace System

variable {m : ℕ} {X : System m} {P : Axis} {i j : Label m}

def speed (X : System m) (P : Axis) (i : Label m) := P (X.vertex i 0)

/-- Parametrize an orbit by its P-coordinate. The graph takes values
in the original state space, so differences of graphs lie in ker P. -/
structure Orbit (X : System m) (P : Axis) (i : Label m) where
  moves : X.speed P i ≠ 0
  time : ℝ → ℝ
  analytic : AnalyticAt ℝ time 0
  zero : time 0 = 0
  hit : ∀ᶠ x in 𝓝 (0 : ℝ), P (X.evolve (corner_cube i) (time x) 0) = x

lemma orbit_exists (h : X.speed P i ≠ 0) : Nonempty (X.Orbit P i) := by
  let f := fun t => P (X.evolve (corner_cube i) t 0)
  have hf : AnalyticAt ℝ f 0 := (P.analyticAt _).comp
    (X.evolve_comp_analytic (corner_cube i) analyticAt_id analyticAt_const rfl rfl)
  have hf₀ : f 0 = 0 := by simp [f]
  have hd : HasDerivAt f (X.speed P i) 0 :=
    P.hasFDerivAt.comp_hasDerivAt _ (X.evolve_deriv_zero (corner_cube i)).self_of_nhds
  obtain ⟨t, ht, ht₀, hi, _⟩ := scalar_inverse hf (hd.deriv.symm ▸ h)
  rw [hf₀] at ht ht₀ hi
  exact ⟨h,t,ht,ht₀,hi⟩

namespace Orbit
variable (G : X.Orbit P i)

def q (x : ℝ) := X.evolve (corner_cube i) (G.time x) 0

@[simp] lemma q_zero : G.q 0 = 0 := by simp [q,G.zero]

lemma q_analytic : AnalyticAt ℝ G.q 0 :=
  X.evolve_comp_analytic (corner_cube i) G.analytic analyticAt_const G.zero rfl

lemma q_tendsto : Tendsto G.q (𝓝 0) (𝓝 0) := by
  simpa using G.q_analytic.continuousAt.tendsto

lemma inverse : ∀ᶠ x in 𝓝 (0 : ℝ), X.evolve (corner_cube i) (-G.time x) (G.q x) = 0 := by
  have ht := (G.analytic.prod (analyticAt_const (v := (0:State)))).continuousAt.tendsto
  rw [G.zero] at ht
  exact ht.eventually (X.evolve_inverse (corner_cube i))

lemma differential :
    ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt G.q (deriv G.time x • X.vertex i (G.q x)) x := by
  have ht := (G.analytic.prod (analyticAt_const (v := (0:State)))).continuousAt.tendsto
  rw [G.zero] at ht
  filter_upwards [ht.eventually (X.evolve_deriv (corner_cube i)), G.analytic.eventually_analyticAt]
    with x hx ha
  exact hx.scomp x ha.differentiableAt.hasDerivAt

lemma unit_speed :
    ∀ᶠ x in 𝓝 (0 : ℝ), deriv G.time x * P (X.vertex i (G.q x)) = 1 := by
  filter_upwards [G.differential,G.hit.eventually_nhds] with x hd he
  have hi : HasDerivAt (P ∘ G.q) 1 x := (hasDerivAt_id' _).congr_of_eventuallyEq he
  simpa only [map_smul,smul_eq_mul] using (P.hasFDerivAt.comp_hasDerivAt _ hd).unique hi

lemma time_leading : Leading 1 G.time (X.speed P i)⁻¹ := by
  have hu := G.unit_speed.self_of_nhds
  rw [G.q_zero] at hu
  have he : deriv G.time 0 = (X.speed P i)⁻¹ := eq_inv_of_mul_eq_one_left hu
  exact Leading.of_deriv G.analytic G.zero (he ▸ G.analytic.differentiableAt.hasDerivAt)

lemma tangent :
    ∀ᶠ x in 𝓝 (0 : ℝ), X.vertex i (G.q x) = P (X.vertex i (G.q x)) • deriv G.q x := by
  filter_upwards [G.differential,G.unit_speed] with x hd he
  rw [hd.deriv,smul_smul,mul_comm,he,one_smul]

lemma leading : Leading 1 G.q ((X.speed P i)⁻¹ • X.vertex i 0) := by
  have hd := G.differential.self_of_nhds
  have he := G.time_leading.deriv.value
  simp only [Nat.cast_zero,zero_add,one_smul] at he
  rw [he,G.q_zero] at hd
  exact Leading.of_deriv G.q_analytic G.q_zero hd

end Orbit
end System
end STLC3
