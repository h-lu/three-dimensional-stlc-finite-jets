/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : ℝ × ℝ → ℝ} {Ξ : Finset Power}

namespace Monom
open PlaneWeight
variable {p : ℝ × ℝ} {A B c₀ d : ℝ} {G : Block → ℝ}


namespace Lift
variable (h : Lift w n f g G)

def alongDir (G : Block → ℝ) (θ : (ℝ × ℝ) → (ℝ × ℝ)) (z : Block) :=
  fderiv ℝ G z (0,θ z.2)

include h

lemma derivative {θ : ℝ × ℝ → ℝ × ℝ} {f' g' : ℝ × ℝ → ℝ}
    (ha : ∀ p, AnalyticAt ℝ θ p) (hc : ∀ z : Block, ∀ t : ℝ,
      w.stretch (z + t • (0,θ z.2)) = w.stretch z + t • θ (w.stretch z))
    (hb : AnalyticAt ℝ f' 0)
    (hf : ∀ p, fderiv ℝ f p (θ p) = f' p)
    (hg : ∀ p, 0 < p.1 → HasDerivAt (fun t : ℝ => g (p+t • θ p)) (g' p) 0) :
    Lift w n f' g' (alongDir G θ) := by
  refine ⟨hb,fun p => analytic_eval (h.smooth p).fderiv
    (analyticAt_const.prod ((ha p).comp (analytic_snd _))),?_,?_⟩
  · intro p hp
    have ht : Tendsto (fun t : ℝ => p + t • θ p) (𝓝 0) (𝓝 p) := by
      simpa only [Pi.add_apply,zero_smul,add_zero] using! (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => p+t • θ p)).tendsto 0
    apply (dir (h.smooth p) (0,θ p)).unique
    apply (hg p hp).congr_of_eventuallyEq
    filter_upwards [((continuous_fst.tendsto p).comp ht).eventually (lt_mem_nhds hp)] with t hh
    simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add] using! h.limit _ hh
  intro p
  have ht := (w.analytic_stretch (0,p)).continuousAt.tendsto
  rw [stretch_zero] at ht
  filter_upwards [(h.smooth p).eventually_analyticAt,(h.scaled p).eventually_nhds,
    ht.eventually h.source.eventually_analyticAt] with z hh he hz
  rw [← hf]
  apply ((dir hh (0,θ z.2)).mul_const (z.1^n)).unique
  apply (dir hz (θ (w.stretch z))).congr_of_eventuallyEq
  have hu : Tendsto (fun t : ℝ => z + t • (0,θ z.2)) (𝓝 0) (𝓝 z) := by
    simpa only [Pi.add_apply,zero_smul,add_zero] using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => z+t • (0,θ z.2))).tendsto 0
  filter_upwards [hu.eventually he] with t ht
  simpa only [hc,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero] using ht

end Lift
end Monom
end FastSector

end STLC3
