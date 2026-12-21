/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightPower
public import STLC3.FiniteRelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E × ℝ → Prop} {x : E}

lemma Rel.right (h : Rel R) :
    Rel (fun x => ∀ᶠ s in 𝓝[>] (0:ℝ), R (x,s)) := by
  apply h.tail.ex.congr
  intro z
  constructor
  · rintro ⟨d,hd,he⟩
    filter_upwards [Ioo_mem_nhdsGT hd] with s hs
    exact he _ hs.1 hs.2
  intro he
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨d,hd,fun _ h₁ h₂ => hd' ⟨h₁,h₂⟩⟩

lemma Rel.upgrade (h : Rel R) (hh : ∃ᶠ s in 𝓝[>] (0:ℝ), R (x,s)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), R (x,s) := by
  obtain ⟨u,hu,he⟩ := Sturm.ultra hh
  exact (h Radius.one ((Radius.one.tuple_const x).prod Radius.regular.point)).holds hu he

theorem Radius.power_below {f : ℝ → ℝ} (hf : one.known f)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), r^n < f r := by
  rcases series hf with hh|⟨d,k,hh⟩
  · obtain ⟨r,hr,he⟩ := (hp.and hh).exists
    exact (hr.ne' he).elim
  obtain ⟨a,ha,ht⟩ := hh.scaled
  have h₀ : 0 ≤ a := ge_of_tendsto ht (by
    filter_upwards [hp,self_mem_nhdsWithin] with r hr hr'
    exact div_nonneg hr.le (Real.rpow_nonneg (show 0 < r from hr').le _))
  have h₁ := half_pos (h₀.lt_of_ne (Ne.symm ha))
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((k:ℝ)/d) 0)
  obtain ⟨hk,hn'⟩ := max_lt_iff.mp hn
  refine ⟨n,by exact_mod_cast hn',?_⟩
  filter_upwards [RayHeight.power_lt hk (a/2)⁻¹,ht.eventually_const_lt (half_lt_self
    (h₀.lt_of_ne (Ne.symm ha))),self_mem_nhdsWithin] with r hr hu hr'
  change 0 < r at hr'
  rw [Real.rpow_natCast,inv_mul_lt_iff₀ h₁] at hr
  exact hr.trans ((lt_div_iff₀ (Real.rpow_pos_of_pos hr' _)).mp hu)

/-- A positive definable corridor admits a pure integer power. -/
theorem Rel.power (hr : Rel R) {g : ℝ → E} (hg : Func g)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), R (g s,t)) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), R (g s,s^n) := by
  obtain ⟨δ,hδ,he⟩ := track hr (hg Radius.one Radius.regular.point) h
  obtain ⟨n,hn,hh⟩ := Radius.power_below hδ (he.mono fun _ hx => hx.1)
  refine ⟨n,hn,?_⟩
  filter_upwards [he,hh,self_mem_nhdsWithin] with s hs hh' hp
  exact hs.2 _ (pow_pos hp _) hh'

end Tame
end STLC3
