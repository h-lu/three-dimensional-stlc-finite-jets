/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeArc
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

namespace Tube
variable {G : Tube B} {C : Graph G}

open Tame.Preparation
variable (P : Model F X B.cube v) (U : Sample C)

open Comparison.Duo
variable {z₀ : Box} {r₀ ζ M : ℝ}

def tangent (W : Comparison.Row) (t : ℝ) : Space := (1,deriv W.H t,deriv W.A t)

lemma tangency (ho : Ordered B D) :
    ∀ᶠ z in box tiny ℝ, ∃ a : ℝ,
      fderiv ℝ (G.map z.1) (mark P U z).2 (tangent (row P U z.1) z.2) =
        a • radial S.Q (C.index z) := by
  have hr := region P U ho
  filter_upwards [pack_analytic hr.height,pack_analytic hr.position,
    box_zero.eventually ((marks P U).eventually G.columns),
    box_zero.eventually C.index_an.eventually_analyticAt,
    box_zero.eventually (at_graph P U).eventually_nhds,
    C.index_limit.eventually self_mem_nhdsWithin,
    C.index_limit.eventually (S.arc.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)]
    with z h₁ h₂ hc hi he hp hq
  let W := row P U z.1
  have hH : DifferentiableAt ℝ W.H z.2 := h₁.differentiableAt
  have hA : DifferentiableAt ℝ W.A z.2 := h₂.differentiableAt
  have hJ : DifferentiableAt ℝ (G.map z.1) (z.2,W.H z.2,W.A z.2) := hc.existsAt
  have hd : HasDerivAt (arc (G.map z.1) W)
      (fderiv ℝ (G.map z.1) (mark P U z).2 (tangent W z.2)) z.2 :=
    hJ.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_id' _).prodMk
      (hH.hasDerivAt.prodMk hA.hasDerivAt))
  let f := fun t => C.index (z.1,t)
  have hf : DifferentiableAt ℝ f z.2 := (hi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _)) rfl).differentiableAt
  have hg : HasDerivAt (S.Q ∘ f) (deriv f z.2 • deriv S.Q (C.index z)) z.2 :=
    hq.differentiableAt.hasDerivAt.scomp z.2 (h := f) hf.hasDerivAt
  refine ⟨deriv f z.2/C.index z,?_⟩
  rw [radial,smul_smul,div_mul_cancel₀ _ (show 0 < C.index z from hp).ne']
  apply hd.unique
  have ht : Tendsto (fun t => (z.1,t)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hg.congr_of_eventuallyEq (ht.eventually he)

lemma decomposition (W : Comparison.Row) (t : ℝ) :
    column W (W.onArc t) =
    W.f t (W.H t,W.A t) • tangent W t - W.L t • moveCol - W.d t • heightCol := by
  ext <;> simp [column,Comparison.Row.onArc,Comparison.Row.space,tangent,moveCol,heightCol,
    Comparison.Row.L,Comparison.Row.d,Comparison.Row.margin,Comparison.Row.drive] <;> ring

def up (z : Pair) := G.K (F.point 0 1) (mark P U z)

/-- The exact drive and margin in the original coordinates. -/
theorem resolve (ho : Ordered B D) :
    ∀ᶠ z in box tiny ℝ, ∃ a : ℝ,
      X.velocity v (S.Q (C.index z)) = a • radial S.Q (C.index z) -
        (row P U z.1).L z.2 • X.velocity u (S.Q (C.index z)) -
        ((row P U z.1).d z.2*z.1^B.l) • up P U z := by
  filter_upwards [tangency P U ho,box_zero.eventually ((marks P U).eventually
    (matches_at P U ho)),tendsto_fst.eventually tiny_pos,box_zero.eventually (at_graph P U)]
    with z ht hm hz he
  obtain ⟨a,ha⟩ := ht
  have hh := hm hz
  let W := row P U z.1
  have h : fderiv ℝ (G.map z.1) (mark P U z).2 (column W (W.onArc z.2)) =
      X.velocity v (arc (G.map z.1) W z.2) := hh.second
  have h₁ : fderiv ℝ (G.map z.1) (mark P U z).2 moveCol =
      X.velocity u (arc (G.map z.1) W z.2) := hh.columns.move
  have h₂ : fderiv ℝ (G.map z.1) (mark P U z).2 heightCol =
      z.1^B.l • up P U z := hh.columns.up
  change arc (G.map z.1) W z.2 = S.Q (C.index z) at he
  rw [he] at h₁
  rw [decomposition,map_sub,map_sub,map_smul,map_smul,map_smul,h₁,h₂,he,ha,
    smul_smul,smul_smul] at h
  exact ⟨_,h.symm⟩

end Tube
end Coupled
end STLC3
