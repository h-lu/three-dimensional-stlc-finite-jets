/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerFibre

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param

variable {B D n m k : ℕ} {θ p : Times n} {d : Fin D} {y : Fin D → ℕ}
    {X : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m} {j : Label m} {Q : Set State}
    {S : Set (Times n)} {γ : Times n × ℝ → Unknown D n}

structure Germ (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (Q : Set State) (p : Times n) (k : ℕ)
    (γ : Times n × ℝ → Unknown D n) : Prop where
  pos : 0 < k
  analytic : AnalyticAt ℝ γ (p,0)
  holds : ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → Condition B d y F i X j Q (curve γ k z)

theorem select (hs : Large S) (hq : FiniteTest (fun x => x ∈ Q))
    (hp : ∀ θ ∈ S, Abundant B d y F i X j b Q θ) :
    ∃ T ⊆ S, Large T ∧ ∃ k γ, ∀ p ∈ T, Germ B d y F i X j Q p k γ := by
  choose! L hL using fun θ hθ => (hp θ hθ).limit
  obtain ⟨T,k,γ,hT,hl,hk,hγ⟩ := select_open
    (x := fun θ => ((base d y,(0,0,L θ,0)) : Unknown D n))
    (P := Condition B d y F i X j Q) (U := univ) hs
    (fun θ hθ => ⟨univ_mem,condition_finite hq _ _,hL θ hθ⟩)
  exact ⟨T,hT,hl,k,γ,fun p hp => ⟨hk,(hγ p hp).1,(hγ p hp).2.2⟩⟩

namespace Germ
variable (h : Germ B d y F i X j Q p k γ)
include h

lemma line : ∀ᶠ s in 𝓝[>] (0:ℝ), Layers d y (γ (p,s)).1 (s^k) ∧
    Evidence B d F i X j Q p (γ (p,s)).1 (γ (p,s)).2 (s^k) := by
  filter_upwards [(vertical p).eventually h.holds,self_mem_nhdsWithin] with s hs hp
  exact hs hp

lemma time_limit : Tendsto (fun s => s^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [id_eq,zero_pow h.pos.ne'] using
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).pow k

lemma layers : AnalyticAt ℝ (fun z => (γ z).1) (p,0) := (analytic_fst _).comp h.analytic

lemma price : AnalyticAt ℝ (fun z => (γ z).2.1) (p,0) :=
  (analytic_fst _).comp ((analytic_snd _).comp h.analytic)

lemma start : AnalyticAt ℝ (fun z => (γ z).2.2.1) (p,0) :=
  (analytic_fst _).comp ((analytic_snd _).comp ((analytic_snd _).comp h.analytic))

lemma normal : AnalyticAt ℝ (fun z => (γ z).2.2.2.1) (p,0) :=
  (analytic_fst _).comp ((analytic_snd _).comp ((analytic_snd _).comp
    ((analytic_snd _).comp h.analytic)))

lemma duration : AnalyticAt ℝ (fun z => (γ z).2.2.2.2) (p,0) :=
  (analytic_snd _).comp ((analytic_snd _).comp ((analytic_snd _).comp
    ((analytic_snd _).comp h.analytic)))

lemma layers_zero : (γ (p,0)).1 = base d y :=
  tendsto_nhds_unique (h.layers.continuousAt.tendsto.comp (vertical p))
    (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (h.line.mono fun _ hs => hs.1.estimate)
        h.time_limit))

lemma price_zero : (γ (p,0)).2.1 = 0 :=
  tendsto_nhds_unique (h.price.continuousAt.tendsto.comp (vertical p))
    (squeeze_zero' (h.line.mono fun _ hs => hs.2.2.2.2.price.1.le)
      (h.line.mono fun _ hs => hs.2.2.2.2.price.2.le) h.time_limit)

lemma start_zero : (γ (p,0)).2.2.1 = 0 :=
  tendsto_nhds_unique (h.start.continuousAt.tendsto.comp (vertical p))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (h.line.mono fun _ hs => hs.2.2.2.2.source.le)
        h.time_limit))

lemma duration_zero : (γ (p,0)).2.2.2.2 = 0 :=
  tendsto_nhds_unique (h.duration.continuousAt.tendsto.comp (vertical p))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (h.line.mono fun _ hs => hs.2.2.2.2.bound.le)
        h.time_limit))

end Germ
end Hierarchy
end STLC3
