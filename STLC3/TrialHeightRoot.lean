/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialSideRoot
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


structure Solution (G : Radial → Space) (Z : Knobs → ℝ) where
  x : Free → ℝ
  y : Free → ℝ
  z : Free → ℝ
  hx : AnalyticAt ℝ x 0
  hy : AnalyticAt ℝ y 0
  hz : AnalyticAt ℝ z 0
  origin : x 0 = 0 ∧ y 0 = 0 ∧ z 0 = 0
  base : ∀ᶠ s in tiny, x (s,0) = 0 ∧ y (s,0) = 0 ∧ z (s,0) = 0
  limit : ∀ᶠ v in 𝓝 (0:ℝ), x (0,v) = 0 ∧ y (0,v) = -v ∧ z (0,v) = Z (v,-v)
  solve : ∀ᶠ p in 𝓝 (0:Free), G (((p,z p),y p),x p) = 0

lemma Form.solve (h : Form G Y Z) (ht : Tendsto (fun v => Z (v,-v)) (𝓝 0) (𝓝 0)) :
    Nonempty (Solution G Z) := by
  obtain ⟨u,w,hh⟩ := h.second
  have hl : AnalyticAt ℝ (fun p => lower p w u) 0 := by
    have ha := (analyticAt_id (𝕜 := ℝ)).prod hh.regular
    exact ha.prod (hh.smooth.comp_of_eq ha (by simp [hh.origin]))
  have hl₀ : lower 0 w u = 0 := by
    dsimp only [lower]
    rw [hh.origin,show ((0:Cost),(0:ℝ)) = 0 from rfl,hh.zero]
    rfl
  let f := fun p => -(G (lower p w u)).2.2
  have ha : AnalyticAt ℝ f 0 :=
    ((analytic_snd _).comp ((analytic_snd _).comp (h.smooth.comp_of_eq hl hl₀))).neg
  have h₀ : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t := by
    have hs : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hs.eventually hh.height] with t he
    change -(G (lower (faceCost (0,t)) w u)).2.2 = t
    rw [he,neg_zero,show Z (0,0) = 0 from h.zero,zero_sub,neg_neg]
  obtain ⟨d,hd,hd₀,he,hb⟩ := root ha h₀
  let g := fun p => (p,d p)
  let k := fun p => (g p,w (g p))
  have hg : AnalyticAt ℝ g 0 := analyticAt_id.prod hd
  have hg₀ : g 0 = 0 := by simp only [g,hd₀]; rfl
  have hw := hh.regular.comp_of_eq hg hg₀
  have hk : AnalyticAt ℝ k 0 := hg.prod hw
  have hk₀ : k 0 = 0 := by simp only [k,hg₀,hh.origin]; rfl
  refine ⟨⟨u ∘ k,w ∘ g,d,hh.smooth.comp_of_eq hk hk₀,hw,hd,
    by simp only [Function.comp_apply,hk₀,hg₀,hh.zero,hh.origin,hd₀,and_self],?_,?_,?_⟩⟩
  · have hs : Tendsto (fun s => ((s,(0:ℝ)),(0:ℝ))) (tiny : Filter ℝ) (𝓝 0) :=
      (tiny_limit.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [hs.eventually hb,h.base,hh.centered,hh.base] with s hp hi hj hk
    have hn : d (s,0) = 0 := hp (by simp only [f,lower,hj,hk,hi,Prod.snd_zero,neg_zero])
    simp only [Function.comp_apply,k,g,hn,hj,hk,and_self]
  · have hs := tendsto_id.prodMk_nhds ht
    have hf : Tendsto faceCost (𝓝 0) (𝓝 0) := (show Continuous faceCost by
      unfold faceCost; fun_prop).tendsto 0
    have hj : Tendsto (fun p : Knobs => (p.1,p.2,-p.1)) (𝓝 0) (𝓝 0) := by
      simpa only [Prod.fst_zero,Prod.snd_zero,neg_zero] using!
        continuousAt_fst.tendsto.prodMk_nhds
          (continuousAt_snd.tendsto.prodMk_nhds (continuousAt_fst (p := (0:Knobs))).tendsto.neg)
    filter_upwards [hs.eventually hh.height,(hf.comp hs).eventually hb,hs.eventually hh.cancel,
      (hj.comp hs).eventually hh.face] with v hp hb hc hu
    have hn : d (0,v) = Z (v,-v) := by
      apply hb
      change -(G (lower (faceCost (v,Z (v,-v))) w u)).2.2 = 0
      simp only [id_eq] at hp
      rw [hp,sub_self,neg_zero]
    change w ((0,v),Z (v,-v)) = -v at hc
    simp only [Function.comp_apply,k,g,hn,hc,and_self,and_true]
    exact hu
  have hi := hg.continuousAt.tendsto
  have hj := hk.continuousAt.tendsto
  rw [hg₀] at hi
  rw [hk₀] at hj
  filter_upwards [he,hi.eventually hh.lateral,hj.eventually hh.fixed] with p hp hi hj
  exact Prod.ext hj (Prod.ext hi (neg_eq_zero.mp hp))

end Hierarchy.Family.MatchEnd

end STLC3
