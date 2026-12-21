/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialImplicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family.MatchEnd
open Tame.Preparation MonotoneChart FastSector.PolynomialFlow FastSector.Spot.Extension

variable {G : Radial → Space} {Y : ℝ} {Z : Knobs → ℝ}


def atZero (p : Space) : Last := (((0,p.1),p.2.1),p.2.2)
lemma atZero_limit : Tendsto atZero (𝓝 0) (𝓝 0) := by
  have ht : Continuous atZero := by unfold atZero; fun_prop
  exact ht.tendsto 0

structure First (G : Radial → Space) (Y : ℝ) (Z : Knobs → ℝ) (u : Last → ℝ) : Prop where
  smooth : AnalyticAt ℝ u 0
  zero : u 0 = 0
  base : ∀ᶠ s in tiny, u (((s,0),0),0) = 0
  face : ∀ᶠ p in 𝓝 0, u (atZero p) = 0
  fixed : ∀ᶠ p in 𝓝 0, (G (p,u p)).1 = 0
  next : ∀ᶠ p in 𝓝 (0:Space), (G (atZero p,u (atZero p))).2 =
    (Y*(p.1+p.2.2),Z (p.1,p.2.2)-p.2.1)

lemma Form.first (h : Form G Y Z) : ∃ u, First G Y Z u := by
  have ht : Tendsto (fun t : ℝ => ((0:Space),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨u,hu,h₀,he,hb⟩ := root ((analytic_fst _).comp h.smooth)
    ((ht.eventually h.point).mono fun _ hh => hh.1)
  have hv : Tendsto (fun p : Space => (p,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hw : Tendsto (fun p : Space => (atZero p,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    atZero_limit.prodMk_nhds tendsto_const_nhds
  have hf : ∀ᶠ p in 𝓝 0, u (atZero p) = 0 := by
    filter_upwards [hw.eventually hb,hv.eventually h.point] with p hp hh
    exact hp hh.1
  refine ⟨u,hu,h₀,?_,hf,he,?_⟩
  · have hs : Tendsto (fun s => ((((s,(0:ℝ)),(0:ℝ)),(0:ℝ)),(0:ℝ))) (tiny : Filter ℝ)
        (𝓝 0) := (((tiny_limit.prodMk_nhds tendsto_const_nhds).prodMk_nhds
          tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [hs.eventually hb,h.base] with s hp hh
    exact hp (congrArg Prod.fst hh)
  filter_upwards [hf,hv.eventually h.point] with p hp hh
  rw [hp]
  exact hh.2 rfl

end Hierarchy.Family.MatchEnd

end STLC3
