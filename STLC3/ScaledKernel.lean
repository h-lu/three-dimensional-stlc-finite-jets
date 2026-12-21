/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledStrip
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

open Position
variable {S₀ : Space → ℝ} {e : ℝ → ℝ} {l : ℝ}

lemma normalize_axis (ht : 0 < t) (ha : a ∈ Icc 0 (2*t)) : a/t ∈ Icc (0:ℝ) 2 :=
  ⟨div_nonneg ha.1 ht.le,(div_le_iff₀ ht).mpr ha.2⟩

lemma normalize_height (ht : 0 < t) (hz : |z| ≤ C*t) : z/t ∈ Icc (-C) C := by
  apply abs_le.mp
  rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]

namespace Scaled
def kernel (S : Space → ℝ) (e : ℝ → ℝ) : Kernel :=
  fun p => S (e p.1.1,p.2 / p.1.1,p.1.2)

lemma valid (h : Scaled S₀ C l) (hm : |l| < M) (hc : M < C)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Range (kernel S₀ e) t 0 (2*t) C M := by
  filter_upwards [he.eventually (h.tube_bound hm),self_mem_nhdsWithin] with t hb ht
  change 0 < t at ht
  have hv (v) (hv : v ∈ Icc (-C) C) (a) (ha : a ∈ Icc 0 (2*t)) :=
    hb (a/t,v) ⟨normalize_axis ht ha,hv⟩
  have hr (v) (hh : v ∈ Icc (-C) C) (a) (ha : a ∈ Icc 0 (2*t)) :
      AnalyticAt ℝ (row (kernel S₀ e) t v) a :=
    (hv v hh a ha).1.comp (f := fun a => (e t,a/t,v))
      (analyticAt_const.prod ((analyticAt_id.fun_div analyticAt_const ht.ne').prod analyticAt_const))
  refine ⟨by positivity,hc,(abs_nonneg l).trans hm.le,
    fun v hh => ⟨fun a ha => (hr v hh a ha).differentiableAt,
      fun a ha => (hr v hh a ha).deriv.continuousAt⟩,
    fun v hh a ha => (hv v hh a ha).2.1,?_⟩
  intro v hh w hw a ha
  have hs := (convex_Icc (-C) C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => S₀ (e t,a/t,z)) (f' := fun z => vertical S₀ (e t,a/t,z))
    (fun z hz => (vertical_deriv (hv z hz a ha).1).hasDerivWithinAt)
    (fun z hz => (hv z hz a ha).2.2) hw hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_div,← div_eq_inv_mul] at hs
  exact hs

theorem strip (h : Scaled S₀ C l) (hm : |l| < M) (hc : M < C)
    (hf : Func e) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    ∃ k : Kernel, Strip k (fun _ => 0) (fun t => 2*t) C M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
        row k t (z/t) a = S₀ (e t,a/t,z/t) := by
  obtain ⟨S',hS,h',he'⟩ := h.extend
  have ht := (Func.fst (E := ℝ) (F := ℝ)).comp (Func.fst (F := ℝ))
  have hk : Func (kernel S' e) := hS.comp
    ((hf.comp ht).prod ((Func.snd.div ht).prod (Func.snd.comp Func.fst)))
  refine ⟨_,⟨hk,Func.const _,(Func.const _).mul Func.id,FiniteGerm.const _,
    from_analytic (analyticAt_const.fun_mul analyticAt_id),h'.valid hm hc he⟩,?_⟩
  filter_upwards [he.eventually he',self_mem_nhdsWithin] with t hh ht a ha z hz
  exact hh _ ⟨normalize_axis ht ha,normalize_height ht hz⟩

end Scaled
end MonotoneChart
end STLC3
