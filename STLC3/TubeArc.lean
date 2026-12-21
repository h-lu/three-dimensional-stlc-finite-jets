/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeOrientation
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

def mark (z : Pair) : Box :=
  (z.1,point (row P U z.1) ((row P U z.1).onArc z.2))

def Graph.index (C : Graph G) (z : Pair) := z.1*C.ρ z

lemma Graph.index_an (C : Graph G) : AnalyticAt ℝ C.index 0 :=
  (analytic_fst _).fun_mul C.ratio
lemma Graph.index_zero (C : Graph G) : C.index 0 = 0 := by simp [index]

lemma Graph.index_limit (C : Graph G) : Tendsto C.index (box tiny ℝ) (𝓝[>] 0) := by
  have ht := C.index_an.continuousAt.tendsto
  rw [C.index_zero] at ht
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.comp box_zero,?_⟩
  have hh := C.ratio.continuousAt.tendsto
  rw [C.one] at hh
  filter_upwards [tendsto_fst.eventually tiny_pos,
    box_zero.eventually (hh.eventually_const_lt one_pos)] with z hs hp
  exact mul_pos hs hp

lemma Graph.prices (C : Graph G) :
    ∀ᶠ z in box tiny ℝ, C.index z ≤ z.1*2 ∧ S.price z.1/2 ≤ S.price (C.index z) ∧
      S.price (C.index z) ≤ 2*S.price z.1 := by
  have ht := C.ratio.continuousAt.tendsto
  rw [C.one] at ht
  have h : Tendsto (fun z : Pair => (z.1,C.ρ z-1)) (box tiny ℝ) (box tiny ℝ) :=
    tendsto_fst.prodMk (by simpa using! (ht.comp box_zero).sub_const 1)
  filter_upwards [h.eventually (radius_stable S.known).comparable,
    tendsto_fst.eventually tiny_pos,tendsto_fst.eventually (S.positive.filter_mono tiny_le),
    C.index_limit.eventually S.positive,box_zero.eventually (ht.eventually_le_const one_lt_two)]
    with z hp hz hs hi hl
  have hd : dilate (z.1,C.ρ z-1) = C.index z := by simp [dilate,index]
  simp only [Function.comp_apply,dilate_zero,hd,abs_of_pos hs,abs_of_pos hi] at hp
  exact ⟨mul_le_mul_of_nonneg_left hl hz.le,hp⟩

lemma marks : Tendsto (mark P U) (𝓝 0) (𝓝 0) := by
  have ht := C.time.continuousAt.tendsto
  have hh := C.height.continuousAt.tendsto
  rw [C.origin] at ht
  rw [C.zero] at hh
  have he : Tendsto (fun z : Pair => ((z.1,z.2,C.H z,C.A z):Box)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds
      (hh.prodMk_nhds ht))
  apply he.congr'
  filter_upwards [graph_eq P U] with z hz
  simp [mark,point,Comparison.Row.onArc,Comparison.Row.space,hz.1,hz.2]

lemma at_graph : ∀ᶠ z in 𝓝 (0:Pair),
    arc (G.map z.1) (row P U z.1) z.2 = S.Q (C.index z) := by
  filter_upwards [graph_eq P U,C.graph] with z h he
  simp only [arc,point,Comparison.Row.onArc,Comparison.Row.space,h.1,h.2,Graph.index,he]

end Tube
end Coupled
end STLC3
