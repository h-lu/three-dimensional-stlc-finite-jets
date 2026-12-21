/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialRadialRoot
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


variable {u : Last → ℝ}
def lower (q : Cost) (w : Cost → ℝ) (u : Last → ℝ) : Radial :=
  ((q,w q),u (q,w q))

def faceCost (p : Knobs) : Cost := ((0,p.1),p.2)

structure Second (G : Radial → Space) (Y : ℝ) (Z : Knobs → ℝ) (u : Last → ℝ)
    (w : Cost → ℝ) : Prop extends First G Y Z u where
  regular : AnalyticAt ℝ w 0
  origin : w 0 = 0
  centered : ∀ᶠ s in tiny, w ((s,0),0) = 0
  cancel : ∀ᶠ p in 𝓝 (0:Knobs), w (faceCost p) = -p.1
  lateral : ∀ᶠ q in 𝓝 0, (G (lower q w u)).2.1 = 0
  height : ∀ᶠ p in 𝓝 (0:Knobs), (G (lower (faceCost p) w u)).2.2 = Z (p.1,-p.1)-p.2

lemma Form.second (h : Form G Y Z) : ∃ u w, Second G Y Z u w := by
  obtain ⟨u,hf⟩ := h.first
  let f := fun p : Last => (G (p,u p)).2.1/Y
  have hn := h.positive.ne'
  have ha : AnalyticAt ℝ f 0 :=
    ((analytic_fst _).comp ((analytic_snd _).comp (h.smooth.comp_of_eq
      (analyticAt_id.prod hf.smooth) (by simp [hf.zero])))).div analyticAt_const hn
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),(0:ℝ),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have h₀ : ∀ᶠ r in 𝓝 (0:ℝ), f (0,r) = r := by
    filter_upwards [ht.eventually hf.next] with r hr
    change (G (atZero (0,0,r),u (atZero (0,0,r)))).2.1/Y = r
    rw [hr,zero_add,mul_div_cancel_left₀ _ hn]
  obtain ⟨w,hw,hw₀,he,hb⟩ := root ha h₀
  let J := fun p : Knobs => (p.1,p.2,-p.1)
  have hh : Tendsto J (𝓝 0) (𝓝 0) := by
    have hc : Continuous J := by unfold J; fun_prop
    simpa [J] using! hc.tendsto 0
  have hc : ∀ᶠ p in 𝓝 (0:Knobs), w (faceCost p) = -p.1 := by
    filter_upwards [hh.eventually hf.next,(atZero_limit.comp hh).eventually hb] with p hp hq
    apply hq
    unfold f
    simp only [Function.comp_apply,hp,J,add_neg_cancel,mul_zero,zero_div]
  refine ⟨u,w,hf,hw,hw₀,?_,hc,?_,?_⟩
  · have hs : Tendsto (fun s => (((s,(0:ℝ)),(0:ℝ)),(0:ℝ))) (tiny : Filter ℝ) (𝓝 0) :=
      ((tiny_limit.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds
        tendsto_const_nhds
    filter_upwards [hs.eventually hb,h.base,hf.base] with s hp hq hk
    apply hp
    simp only [f,hk,hq,Prod.snd_zero,Prod.fst_zero,zero_div]
  · exact he.mono fun _ hp => (div_eq_zero_iff.mp hp).resolve_right hn
  filter_upwards [hc,hh.eventually hf.next] with p hc hp
  rw [lower,hc]
  exact congrArg Prod.snd hp

end Hierarchy.Family.MatchEnd

end STLC3
