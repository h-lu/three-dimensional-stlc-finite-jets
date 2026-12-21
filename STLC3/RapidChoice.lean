/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UpperTest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

open Tame.Radius

lemma Ray.rapid_known {L : Axis} {R : ℝ} {q : ℝ → State} {r ε j : ℝ → ℝ}
    (hr : one.known r) (he : one.known ε) (hj : one.known j)
    (hr₀ : Tendsto r (𝓝[>] 0) (𝓝 0)) (he₀ : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hj₀ : Tendsto j (𝓝[>] 0) (𝓝 0))
    (hh : ∀ᶠ s in 𝓝[>] 0, Hit X L R q (r s) (ε s) (j s)) : Rapid X L R q := by
  have ht := (one.tuple_scalar hr).prod ((one.tuple_scalar he).prod (one.tuple_scalar hj))
  obtain ⟨d,hd,u,hu,h₀,h⟩ := tuple_arc ht (hr₀.prodMk_nhds (he₀.prodMk_nhds hj₀))
  refine ⟨fun s => (u s).1,fun s => (u s).2.1,fun s => (u s).2.2,
    (analytic_fst _).comp hu,by simp [h₀],(analytic_fst _).comp ((analytic_snd _).comp hu),
    by simp [h₀],(analytic_snd _).comp ((analytic_snd _).comp hu),?_⟩
  filter_upwards [h,(powers hd).eventually hh] with s hs hs'
  rw [← hs]
  exact hs'

lemma secant_quotient {f q d : ℝ → ℝ} (hf : Puiseux f) (hq : one.known q) (hd : one.known d)
    (ht : Tendsto q (𝓝[>] 0) (𝓝[>] 0)) (he : ∀ᶠ s in 𝓝[>] (0:ℝ), d s ∈ Ioc (0:ℝ) 1) :
    let u := fun s => |f (q s) - f ((1-d s)*q s)| / d s
    one.known u ∧ Tendsto u (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  constructor
  · obtain ⟨g,hg,_,hr⟩ := hf.tame
    have h₁ := (hg one (one.tuple_scalar hq)).scalar
    have h₂ := (hg one (one.tuple_scalar (one.mul (one.sub (one.const 1) hd) hq))).scalar
    apply one.congr (one.div (one.abs (one.sub h₁ h₂)) hd)
    filter_upwards [ht.eventually hr,he,ht.eventually self_mem_nhdsWithin] with s hs hd hp
    rw [hs (q s) (right_mem_Icc.mpr (le_of_lt hp)),hs _ (inner_mem hp ⟨hd.1.le,hd.2⟩)]
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [ht.eventually (hf.secants_small (half_pos hη)),he] with s hs hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (abs_nonneg _) hd.1.le)]
  exact ((div_le_iff₀ hd.1).mpr (hs (d s) ⟨hd.1.le,hd.2⟩)).trans_lt (half_lt_self hη)
end System
end STLC3
