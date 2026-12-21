/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowTrial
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

variable {I J : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

omit [NormedSpace ℝ I] in
lemma box_zero : Tendsto id (box tiny I) (𝓝 (0:ℝ × I)) :=
  (tiny_limit.comp tendsto_fst).prodMk_nhds tendsto_snd

lemma box_pack {f : ℝ × I → J} (hf : AnalyticAt ℝ f 0) : Pack tiny f :=
  ((pack_param I tiny_limit).prod (pack_var tiny I)).bind box_zero hf

def relative (C : Graph G) (z : Box) : Box :=
  (z.1,z.2.1,z.2.2 + (C.H (z.1,z.2.1),C.A (z.1,z.2.1)))

lemma rel_zero (C : Graph G) : relative C 0 = 0 := by
  change ((0,0,(0:Pair) + (C.H 0,C.A 0)):Box) = 0
  rw [C.zero,C.origin,zero_add]
  rfl

lemma rel_regular (C : Graph G) : AnalyticAt ℝ (relative C) 0 := by
  have h := analytic_fst (0:Box)
  have ht := (analytic_fst _).comp (analytic_snd (0:Box))
  have hw := (analytic_snd _).comp (analytic_snd (0:Box))
  exact h.prod (ht.prod (hw.fun_add ((C.height.prod C.time).comp_of_eq (h.prod ht) rfl)))

def place (z : Box) := (z.1,Comparison.onSurface (row P U z.1) z.2)

lemma place_eq : place P U =ᶠ[𝓝 0] relative C := by
  have ht : Tendsto (fun z : Box => (z.1,z.2.1)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_fst.tendsto.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually (graph_eq P U)] with z hz
  simp only [place,Comparison.onSurface,Comparison.Row.graph,relative,hz.1,hz.2]

lemma place_tends : Tendsto (place P U) (box tiny Space) (𝓝 0) := by
  have ht := (rel_regular C).continuousAt.tendsto
  rw [rel_zero] at ht
  exact (ht.congr' (place_eq P U).symm).comp box_zero

lemma placed : Pack tiny (place P U) :=
  (box_pack (rel_regular C)).congr (box_zero.eventually (place_eq P U).symm)

theorem region (ho : Ordered B D) : Comparison.Region tiny (row P U) := by
  obtain ⟨A,hA,he⟩ := G.representation ho
  have hp : Pack tiny (fun z : Box => P.value (U.trial.p z.1,(place P U z).2)) := by
    apply ((placed P U).bind (place_tends P U) hA).congr
    filter_upwards [(place_tends P U).eventually (field_eq P U),(place_tends P U).eventually he,
      tendsto_fst.eventually tiny_pos] with z h h' hz
    exact ((h.trans (h' hz).2)).symm
  have hq := (box_zero.eventually (graph_eq P U))
  have h₂ := hp.linear (ContinuousLinearMap.snd ℝ ℝ Pair)
  exact ⟨(box_pack C.height).congr (hq.mono fun _ h => h.2.symm),
    (box_pack C.time).congr (hq.mono fun _ h => h.1.symm),
    hp.linear (ContinuousLinearMap.fst ℝ ℝ Pair),
    h₂.linear (ContinuousLinearMap.fst ℝ ℝ ℝ),h₂.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)⟩

end Tube
end Coupled
end STLC3
