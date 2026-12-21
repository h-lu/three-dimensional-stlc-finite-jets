/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

lemma correction (h : (f.spot C j 0).Basic) (hL : 0 < L) :
    ∃ g : ℝ × ℝ → Space, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ s in tiny, g (s,0) = 0) ∧
      (∀ᶠ d in 𝓝 (0:ℝ), g (0,d) = (0,0,d)) ∧
      ∀ᶠ p in Tame.Preparation.box tiny ℝ, f.exitMap C j
        (p.1,(f.spot C j 0).q p.1 + p.1^L • g p) = f.stop p.1 + (p.1^L*p.2) • F.ez := by
  obtain ⟨G,hG,h₀,hz,he⟩ := exit_unit h hL
  let R := fderiv ℝ C.read 0
  have hi : ∀ᶠ v in 𝓝 0, (R ∘ G) (0,v) = v := Eventually.of_forall fun v => by
    rw [Function.comp_apply,h₀,lens_cancel]
  obtain ⟨u,hu,hu₀,hf,hr⟩ := implicit_id ((R.analyticAt _).comp hG) hi
  let E := fun d : ℝ => ((0,0,d) : Space)
  let J := fun p : ℝ × ℝ => (p.1,E p.2)
  let g := u ∘ J
  have hE : AnalyticAt ℝ E 0 := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hJ : AnalyticAt ℝ J 0 := (analytic_fst _).prod (hE.comp_of_eq (analytic_snd _) rfl)
  have hg : AnalyticAt ℝ g 0 := hu.comp_of_eq hJ rfl
  have hg₀ : g 0 = 0 := hu₀
  refine ⟨g,hg,hg₀,?_,?_,?_⟩
  · have ht : Tendsto (fun s => (s,(0:Space))) (tiny : Filter ℝ) (𝓝 0) :=
      tiny_limit.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hr] with s hs
    simpa only [Function.comp_apply,hz,map_zero] using! hs
  · have ht : Tendsto (fun d : ℝ => ((0:ℝ),E d)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds hE.continuousAt.tendsto
    filter_upwards [ht.eventually hr] with d hd
    simpa only [Function.comp_apply,h₀,R,lens_cancel] using! hd
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1,g p)) (Tame.Preparation.box tiny ℝ)
      (Tame.Preparation.box tiny Space) :=
    tendsto_fst.prodMk (by
      simpa only [hg₀] using hg.continuousAt.tendsto.mono_left (show Tame.Preparation.box tiny ℝ ≤ 𝓝 0 from Coupled.Tube.box_zero))
  have hj := hJ.continuousAt.tendsto
  rw [show J 0 = 0 from rfl] at hj
  filter_upwards [ht.eventually he,(hj.mono_left Coupled.Tube.box_zero).eventually hf] with p hp hq
  change fderiv ℝ C.read 0 (G (p.1,g p)) = E p.2 at hq
  have hc := C.write_read.self_of_nhds (G (p.1,g p))
  rw [C.read_zero,hq,show E p.2 = (0,0,p.2) from rfl,lens_vertical] at hc
  rw [hp,← hc,smul_smul]

end Hierarchy.Family

end STLC3
