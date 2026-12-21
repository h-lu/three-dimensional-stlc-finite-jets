/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordFeasible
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

open FastSector.PolynomialFlow MatchEnd
variable {J : Individual C (i x)} {J' : Individual C (i z)}
    {R₀ : (f.spot C x 1).Extension L J} {R₁ : (f.spot C z 0).Extension L J'}
    {U : (f.spot C z 0).Shifted L R₀.down} {T₀ : f.Target C z L}

namespace MatchEnd.Solution
variable (E : Solution (residual R₀ R₁ U T₀) (heightPart R₀ R₁))
    (A : f.Revision x z L (R₀.opening.state C) (U.state C))

def objective (u v : ℝ → ℝ) (p : Free) :=
  E.z p+(u p.1*(R₀.time*p.2) + A.fee (E.plug p) + v p.1*(R₁.time*E.y p))

lemma objective_an (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (E.objective A u v) 0 := by
  have h₁ := hu.comp_of_eq (analytic_fst (0:Free)) rfl
  have h₂ := hv.comp_of_eq (analytic_fst (0:Free)) rfl
  exact E.hz.fun_add (((h₁.fun_mul (analyticAt_const.fun_mul (analytic_snd _))).fun_add
    (A.cost.comp_of_eq E.plug_an E.plug_zero)).fun_add (h₂.fun_mul (analyticAt_const.fun_mul E.hy)))

lemma objective_face (u v : ℝ → ℝ) :
    ∀ᶠ r in 𝓝 (0:ℝ), E.objective A u v (0,r) =
      R₀.height*liftHeight J.key.2 r - R₁.height*liftHeight J'.key.2 r +
        r*(u 0*R₀.time-v 0*R₁.time) := by
  have ht : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [E.limit,ht.eventually A.free] with r h hr
  simp only [objective,h.2.2,heightPart_diag,plug,h.1,hr,h.2.1]
  ring

lemma objective_eq (b : ℝ≥0) (he : x < z)
    (hu : ∀ᶠ s in tiny, f.toll s x*s^R₀.index = s^L*u s)
    (hv : ∀ᶠ s in tiny, f.toll s z*s^R₁.index = s^L*v s) :
    ∀ᶠ p in variations, f.excess b p.1 (E.word A p) = p.1^L*E.objective A u v p := by
  filter_upwards [E.word_flow A he,tendsto_fst.eventually hu,tendsto_fst.eventually hv,
    E.plug_limit.eventually A.paid] with p hp hl hr hh
  rw [f.excess_vertical b hp,word,part,splice_charge f he]
  change charge (f.toll p.1) (A.dur (E.plug p)) =
    charge (f.toll p.1) (inside x z (f.dur p.1))+p.1^L*A.fee (E.plug p) at hh
  rw [hh,Spot.Extension.lapse,Spot.Extension.lapse,← mul_assoc (f.toll p.1 x),hl,
    ← mul_assoc (f.toll p.1 z),hr]
  unfold objective
  ring

lemma objective_min (H₀ : f.Scene b α μ R k) (he : x < z) (hx : f.Live x) (hz : f.Live z)
    (hu : ∀ᶠ s in tiny, f.toll s x*s^R₀.index = s^L*u s)
    (hv : ∀ᶠ s in tiny, f.toll s z*s^R₁.index = s^L*v s) :
    ∀ᶠ s in tiny, IsLocalMin (fun r => E.objective A u v (s,r)) 0 := by
  filter_upwards [E.compare A H₀ he hx hz,(E.objective_eq A b he hu hv).curry,E.word_base A he,
    show ∀ᶠ s : ℝ in tiny, 0 < s from tiny_le self_mem_nhdsWithin] with s h hn h₀ hs
  have hb := hn.self_of_nhds
  rw [h₀] at hb
  have he' : f.excess b s (f.dur s) = 0 := by simp [excess,stop]
  filter_upwards [h,hn] with r hr hh
  apply le_of_mul_le_mul_left _ (pow_pos hs L)
  rw [← hb,he',← hh]
  exact hr

end MatchEnd.Solution

end Hierarchy.Family

end STLC3
