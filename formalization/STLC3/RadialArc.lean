/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LeadCompare
public import STLC3.Exclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Leading
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k n : ℕ} {f : ℝ → E} {g : ℝ → H} {u : E} {v : H} {C : ℝ}

lemma quotient {r : ℝ → ℝ} {a : ℝ} (hf : Leading k f u) (hr : Leading k r a) (ha : a ≠ 0) :
    Tendsto (fun s => (r s)⁻¹ • f s) (𝓝[>] (0:ℝ)) (𝓝 (a⁻¹ • u)) := by
  refine ((hr.scaled.inv₀ ha).smul hf.scaled).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [smul_smul,smul_eq_mul,mul_inv_rev,inv_inv,mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs)),mul_one]

lemma radius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ℝ → V} {e : V} (hf : Leading k p e) (he : e ≠ 0) :
    ∃ r : ℝ → ℝ, Leading k r ‖e‖ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), r s = ‖p s‖ := by
  obtain ⟨g,hg,rfl,hh⟩ := hf
  have ha : AnalyticAt ℝ (fun s => ‖g s‖) 0 := by
    have hc : 0 < ‖g 0‖^2 := by positivity
    refine ((Tame.real_power_analytic hc (1/2)).comp_of_eq (analytic_sqnorm hg) rfl).congr ?_
    exact Eventually.of_forall fun s => by
      change (‖g s‖^2) ^ (1/2:ℝ) = ‖g s‖
      rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨fun s => s^k • ‖g s‖,⟨_,ha,rfl,Eventually.of_forall fun _ => rfl⟩,?_⟩
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hp
  rw [hs,norm_smul,Real.norm_of_nonneg (pow_nonneg (le_of_lt hp) _),smul_eq_mul]

end Leading

/-- Analytic representatives of an arc and its positive radius, with
the common leading exponent recorded. -/
structure RadialArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ → E) where
  k : ℕ
  v : E
  pos : 0 < k
  ne : v ≠ 0
  leading : Leading k p v
  r : ℝ → ℝ
  radius : Leading k r ‖v‖
  eq : ∀ᶠ s in 𝓝[>] (0:ℝ), r s = ‖p s‖

namespace RadialArc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ → E} (A : RadialArc p)

theorem exists_of_arc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : ℝ → V} (h : AnalyticAt ℝ g 0) (hz : g 0 = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), g s ≠ 0) : Nonempty (RadialArc g) := by
  obtain ⟨k,v,hv,hl⟩ := Leading.exists_of_nonzero h (by
    intro he
    obtain ⟨_,h₁,h₂⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact h₁ h₂)
  obtain ⟨r,hr,hh⟩ := hl.radius hv
  exact ⟨⟨k,v,hl.positive_degree hv hz,hv,hl,r,hr,hh⟩⟩

def direction : E := ‖A.v‖⁻¹ • A.v
lemma unit : ‖A.direction‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr A.ne)]

lemma r_pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < A.r s := A.radius.pos (norm_pos_iff.mpr A.ne)

lemma vpos : 0 < (A.k:ℝ) * ‖A.v‖ :=
  mul_pos (Nat.cast_pos.mpr A.pos) (norm_pos_iff.mpr A.ne)

lemma speed : Leading A.k (radial A.r) ((A.k:ℝ) * ‖A.v‖) := A.radius.euler A.pos
lemma outward : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < radial A.r s := A.speed.pos A.vpos

lemma growth :
    Tendsto (fun s => radial A.r s / A.r s) (𝓝[>] (0:ℝ)) (𝓝 (A.k:ℝ)) := by
  have hh := A.speed.quotient A.radius (norm_ne_zero_iff.mpr A.ne)
  simpa only [smul_eq_mul,← div_eq_inv_mul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr A.ne)]
    using hh

lemma ray :
    Tendsto (fun s => (A.r s)⁻¹ • p s) (𝓝[>] (0:ℝ)) (𝓝 A.direction) :=
  A.leading.quotient A.radius (norm_ne_zero_iff.mpr A.ne)

lemma tangent [CompleteSpace E] :
    Tendsto (fun s => (radial A.r s)⁻¹ • radial p s) (𝓝[>] (0:ℝ)) (𝓝 A.direction) := by
  have hh := (A.leading.euler A.pos).quotient A.speed A.vpos.ne'
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast A.pos.ne'
  rwa [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hk,mul_one] at hh

end RadialArc
end STLC3
