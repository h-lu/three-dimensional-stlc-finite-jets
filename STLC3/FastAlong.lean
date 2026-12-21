/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame.Preparation

theorem Along.of_parameter {Q : ℝ → ℝ → State} {d p : ℝ → ℝ} {q : ℝ → State}
    {C : ℝ} {u : ℝ → ℝ} (hC : 0 < C) (hu : Tendsto u (tiny : Filter ℝ) (𝓝 0))
    (he : ∀ᶠ z in box tiny ℝ, ∃ s ∈ Ioc 0 (u z.1),
      q s = Q z.1 z.2 ∧ p s ≤ C*d z.1) :
    Along tiny Q d q p := by
  obtain ⟨δ,hδ,hh⟩ := box_bound he
  refine ⟨C,δ,hC,hδ,?_⟩
  intro U hU
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  filter_upwards [hh,hu.eventually_lt_const hr] with t ht hu s hs'
  obtain ⟨a,ha,he⟩ := ht s (by rwa [Real.norm_eq_abs])
  exact ⟨a,hs ⟨ha.1,ha.2.trans_lt hu⟩,he⟩

theorem Along.compose {Q : ℝ → ℝ → State} {d p φ : ℝ → ℝ} {q : ℝ → State}
    (h : Along tiny Q d (q ∘ φ) (p ∘ φ)) (ht : Tendsto φ (𝓝[>] 0) (𝓝[>] 0)) :
    Along tiny Q d q p := by
  obtain ⟨C,δ,hC,hδ,hs⟩ := h
  refine ⟨C,δ,hC,hδ,fun U hU => ?_⟩
  filter_upwards [hs _ (ht hU)] with i hi s hh
  obtain ⟨a,ha,he⟩ := hi s hh
  exact ⟨φ a,ha,he⟩

end Comparison

namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}

variable {hz : X.velocity v 0 = 0} {G : Comparison.Row} {J : Space → State}

open Comparison.Duo
variable {q : ℝ → State} {f : ℝ → ℝ}

lemma along (P : Model D v) (U : Sample A H) (h : D.Contest v C A H)
    (ht : Dial T) (hc : 0 < c)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), D.target A H (T s) = q s ∧ c*f s ≤ D.margin v A H (T s)) :
    Comparison.Along tiny (fun t => arc (chart D A t) (row P U t))
      (fun t => t*fee D v A H t) q f := by
  obtain ⟨φ,hφ⟩ := ht.reindex
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), D.target A H t = q (φ t) ∧ c*f (φ t) ≤ D.margin v A H t := by
    filter_upwards [hφ.hit,hφ.near.eventually he] with t hi he
    rwa [hi] at he
  have hu : Tendsto (fun t => t*2) (tiny : Filter ℝ) (𝓝 0) := by
    simpa using tiny_limit.mul_const 2
  refine Comparison.Along.compose (Comparison.Along.of_parameter
    (show 0 < 4/c by positivity) hu ?_) hφ.near
  filter_upwards [tendsto_fst.eventually tiny_pos,graph_place P U,dilate_limit.eventually hh,
    dilate_limit.eventually self_mem_nhdsWithin,dilate_limit.eventually h.drop,
    tendsto_fst.eventually (h.drop.filter_mono tiny_le),
    (radius_stable (margin_known h)).comparable,
    (tendsto_snd (f := (tiny : Filter ℝ)) (g := 𝓝 (0:ℝ))).eventually_lt_const one_pos]
    with z ht hg hs hp hd hd' hm hw
  refine ⟨dilate z,⟨hp,mul_le_mul_of_nonneg_left (by linarith) ht.le⟩,?_,?_⟩
  · change q (φ (dilate z)) = D.I (place A z.1 (z.2,(row P U z.1).graph z.2))
    rw [hg]
    exact hs.1.symm
  simp only [Function.comp_apply,dilate_zero,abs_of_pos hd,abs_of_pos hd'] at hm
  simp only [Function.comp_apply,fee,mul_div_cancel₀ _ ht.ne']
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [hs.2,hm.2]

end Short
end Channel
end MonotoneChart
end STLC3
