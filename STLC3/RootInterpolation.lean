/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootBlow

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [SecondCountableTopology A] {f : Point A → ℝ}
    {u : A → ℝ → ℝ} {s : Set A} {k : ℕ}

theorem root_blow (hs : Large s) (h : ∀ p ∈ s, RootData (k+1) f u p)
    (hz : ∀ p ∈ s, ¬∀ᶠ y in 𝓝 (u p 0), f ((p,0),y) = 0) :
    ∃ (T : Set A) (c : A → ℝ) (g : Point A → ℝ), T ⊆ s ∧ Large T ∧
      ∀ p ∈ T, AnalyticAt ℝ c p ∧ c p = u p 0 ∧ RootData k g (slopes u) p := by
  obtain ⟨S,c,hS,hL,hc⟩ := root_center hs h hz
  obtain ⟨a,ha⟩ := hL.graph (fun p => slopes u p 0)
  obtain ⟨hc₁,hc₂,hc₃⟩ := hc a ha.mem
  have hf : AnalyticAt ℝ f ((a,0),c a) := by rw [hc₂]; exact (h a (hS ha.mem)).analytic
  obtain ⟨g,hg,he⟩ := blow_divide hf hc₁ hc₃ (slopes u a 0)
  let B := fun z : A × ℝ => ((z.1,(0:ℝ)),z.2)
  have hb : ContinuousAt B (a,slopes u a 0) := by unfold B; fun_prop
  have hl := ha.retain (hb.tendsto.eventually (hg.eventually_analyticAt.and he.eventually_nhds))
  obtain ⟨T,G,hT,hT',hG⟩ := root_divide (u := slopes u) (f := g) hl
    (fun p hp => ((h p (hS hp.1)).blowup (hc p hp.1).2.1 hp.2.1 hp.2.2).1)
    (fun p hp => ((h p (hS hp.1)).blowup (hc p hp.1).2.1 hp.2.1 hp.2.2).2)
  exact ⟨T,c,G,fun _ hp => hS (hT hp).1,hT',fun p hp =>
    ⟨(hc p (hT hp).1).1,(hc p (hT hp).1).2.1,hG p hp⟩⟩

/-- Simultaneous interpolation of the selected germs on a nonmeagre
subset. The induction parameter counts zeros of the derivative along
each root, not the degree of a defining polynomial. -/
theorem root_interpolate (hs : Large s) (h : ∀ p ∈ s, RootData k f u p) :
    Interpolates s u := by
  induction k generalizing f u s with
  | zero => exact root_regular hs h
  | succ k ih =>
    rcases hs.split (fun p => ∀ᶠ y in 𝓝 (u p 0), f ((p,0),y) = 0) with hl|hl
    · obtain ⟨T,g,hT,hT',hg⟩ := root_divide hl (fun p hp => h p hp.1) (fun _ hp => hp.2)
      exact (ih hT' hg).mono (fun _ hp => (hT hp).1)
    obtain ⟨T,c,g,hT,hT',hg⟩ := root_blow hl (fun p hp => h p hp.1) (fun _ hp => hp.2)
    obtain ⟨S,w,hS,hL,hw⟩ := ih hT' (fun p hp => (hg p hp).2.2)
    refine ⟨S,fun z => c z.1 + z.2*w z,fun _ hp => (hT (hS hp)).1,hL,?_⟩
    intro p hp
    obtain ⟨hc,hc',_⟩ := hg p (hS hp)
    refine ⟨(hc.comp (f := Prod.fst) (x := (p,(0:ℝ))) (analytic_fst _)).fun_add
      ((analytic_snd _).fun_mul (hw p hp).1),?_⟩
    filter_upwards [(hw p hp).2] with t ht
    rw [ht]
    exact congrArg Prod.snd (blow_slopes hc' t)

end Param
end STLC3
