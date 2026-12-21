/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PaddedSuffix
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

abbrev variations := Tame.Preparation.box tiny ℝ
lemma variations_le : variations ≤ 𝓝 (0:Free) := Coupled.Tube.box_zero

def plug (p : Free) : Trial := (p.1,p.2,E.x p)

lemma plug_zero : E.plug 0 = 0 := by
  unfold plug
  rw [E.origin.1]
  rfl

lemma plug_an : AnalyticAt ℝ E.plug 0 :=
  (analytic_fst _).prod ((analytic_snd _).prod E.hx)

lemma plug_limit : Tendsto E.plug variations trials := by
  have ht := E.hx.continuousAt.tendsto
  rw [E.origin.1] at ht
  exact tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (ht.mono_left variations_le))

lemma end_limit : Tendsto (fun p => (E.plug p,E.y p)) variations (trials ×ˢ 𝓝 0) := by
  have ht := E.hy.continuousAt.tendsto
  rw [E.origin.2.1] at ht
  exact E.plug_limit.prodMk (ht.mono_left variations_le)

lemma last_limit : Tendsto (fun p : Free => (p.1,E.z p)) variations variations := by
  have ht := E.hz.continuousAt.tendsto
  rw [E.origin.2.2] at ht
  exact tendsto_fst.prodMk (ht.mono_left variations_le)

lemma fitted : ∀ᶠ p in variations, f.suffix p.1 z.val
    (X.evolve (corner_cube (i z)) (R₁.lapse p.1 (E.y p)) (U.state C (E.plug p))) =
    f.stop p.1+(p.1^L*E.z p) • F.ez := by
  filter_upwards [E.end_limit.eventually (R₀.arrive_flow R₁ U),
    E.last_limit.eventually T₀.match_end,E.solve.filter_mono variations_le] with p hm ht he
  have hr : R₀.arrive R₁ U (E.plug p,E.y p) = T₀.pos (p.1,E.z p) :=
    sub_eq_zero.mp he
  rw [show p.1 = (E.plug p).1 from rfl] at *
  rw [hm,hr]
  exact ht

def part (p : Free) := padded x z (R₀.lapse p.1 p.2) (A.dur (E.plug p)) (R₁.lapse p.1 (E.y p))

lemma left_an : AnalyticAt ℝ (fun p : Free => R₀.lapse p.1 p.2) 0 :=
  R₀.lapse_an 0

lemma right_an : AnalyticAt ℝ (fun p : Free => R₁.lapse p.1 (E.y p)) 0 :=
  (R₁.lapse_an 0).comp_of_eq ((analytic_fst _).prod E.hy) (Prod.ext rfl E.origin.2.1)

lemma part_an : AnalyticAt ℝ (E.part A) 0 :=
  ((left_an (R₀ := R₀)).fun_smul analyticAt_const |>.fun_add
    (A.smooth.comp_of_eq E.plug_an E.plug_zero)).fun_add (E.right_an.fun_smul analyticAt_const)

lemma part_zero : E.part A 0 = 0 := by
  simp [part,padded,E.plug_zero,A.small]

end MatchEnd.Solution

end Hierarchy.Family

end STLC3
