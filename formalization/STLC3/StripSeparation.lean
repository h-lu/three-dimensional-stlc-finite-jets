/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Specialize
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

variable {G : ℝ × ℝ → ℝ}

theorem separates (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hg : Func G) :
    ∃ N : ℕ, ∀ᶠ i in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      r^N < |H.P i r-G (ε,r)| := by
  obtain ⟨x,_,he⟩ := specialize hg
  by_contra h
  apply H.no_known ha hc (known_fibre hg x)
  intro k
  have hn := not_exists.mp h (k+1)
  apply Frequently.mono (not_eventually.mp hn)
  intro i hi
  apply he
  have hr := (field one).tuple_scalar (radius one)
  have hh := (field one).abs ((field one).sub ((H.P_func i (field one) hr).scalar)
    ((hg (field one) ((param regular.point).prod hr)).scalar))
  rcases (field one).dichotomy hh ((field one).pow (radius one) (k+1)) with h₁|h₁
  · exact eventually_curry_iff.mp h₁
  exact (hi (eventually_curry_iff.mp h₁)).elim

lemma off_strip (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hg : Func G) :
    ∀ᶠ i in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      G (ε,r) ∉ H.strip i r := by
  obtain ⟨N,he⟩ := H.separates ha hc hg
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he,
    (H.grows ha hc).eventually (eventually_gt_atTop (N:ℝ))] with i hs hi
  have hh : (N:ℝ) < H.mid i := hi.trans (by exact_mod_cast H.lt_mid i)
  filter_upwards [hs] with ε hε
  filter_upwards [hε,Ioo_mem_nhdsGT one_pos] with r hr hr' ht
  rw [abs_sub_comm,← Real.rpow_natCast] at hr
  exact hr.not_ge ((mem_strip.mp ht).trans
    (Real.rpow_le_rpow_of_exponent_ge hr'.1 hr'.2.le hh.le))

/-- Every tame predicate in height is constant throughout all
sufficiently advanced strips. One small positive parameter is allowed. -/
theorem fixed_high (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {P : (ℝ × ℝ) × ℝ → Prop} (hp : Rel P) :
    ∀ᶠ i in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ u ∈ H.strip i r, ∀ v ∈ H.strip i r, P ((ε,r),u) ↔ P ((ε,r),v) := by
  obtain ⟨m,f,hf,he⟩ := hp.boundary_list
  filter_upwards [eventually_all.mpr (fun i => H.off_strip ha hc (hf i))] with i hi
  filter_upwards [eventually_all.mpr hi] with ε hε
  filter_upwards [eventually_all.mpr hε] with r hr
  apply constant_on_interval isPreconnected_Icc
  intro u hu hb
  obtain ⟨j,rfl⟩ := he _ _ hb
  exact hr j hu

lemma strip_nested (H : ContactSequence A) (hl : l ≤ n) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), H.strip n r ⊆ H.strip l r := by
  rcases hl.eq_or_lt with rfl|hl
  · exact Eventually.of_forall fun _ => Subset.rfl
  obtain ⟨K,hK,h⟩ := H.P_tail (Nat.succ_le_succ hl.le)
  have hh := (H.strict.monotone hl).trans (H.lt_mid n).le
  filter_upwards [Ioo_mem_nhdsGT one_pos,power_lt
    (by exact_mod_cast H.mid_lt l : (H.mid l:ℝ) < H.k (l+1)) (K+1)] with r hr he z hz
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (Rat.cast_mono hh)
  apply mem_strip.mpr
  apply (abs_sub_le _ (H.P (n+1) r) _).trans
  linarith only [he,h₁,mem_strip.mp hz,h r ⟨hr.1,hr.2.le⟩]

end ContactSequence

end Study
end System
end STLC3
