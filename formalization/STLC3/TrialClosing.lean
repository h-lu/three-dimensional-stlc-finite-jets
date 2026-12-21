/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialLaunch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

open Hierarchy.Family
variable {Φ Ψ : Knobs → Space} {C₁ : Lens V} {w' : PlaneWeight} {k₀ : Knobs}

open Lens.Model
variable {α : ℝ → ℝ} {β : ℝ} {U : S.Shifted L Φ} {A : C.Model w 0 L i}
    {B : BoxTime → Space}

open PolynomialFlow
variable {J : Individual C i}

namespace Extension
variable (R₀ : S.Extension L J)

variable {J' : Individual C j} (R₁ : D.Extension L J') (U : D.Shifted L R₀.down)
abbrev Ends := Trial × ℝ

def arrive (p : Ends) := R₁.move ((p.1.1,U.δ p.1),p.2)

lemma arrive_an : AnalyticAt ℝ (R₀.arrive R₁ U) 0 :=
  R₁.smooth.comp_of_eq ((((analytic_fst _).comp (analytic_fst _)).prod
    (U.analytic.comp_of_eq (analytic_fst _) rfl)).prod (analytic_snd _)) (by simp [U.zero])

lemma arrive_zero : R₀.arrive R₁ U 0 = 0 := by
  simp only [arrive,Prod.fst_zero,Prod.snd_zero,U.zero]
  exact R₁.zero

lemma arrive_base : ∀ᶠ s in tiny, R₀.arrive R₁ U ((s,0),0) = 0 := by
  filter_upwards [R₁.fixed,U.base] with s hh he
  rw [arrive,he,hh]

lemma arrive_flow :
    ∀ᶠ p in trials ×ˢ 𝓝 (0:ℝ),
      X.evolve (corner_cube j) (R₁.lapse p.1.1 p.2) (U.state C p.1) =
        C.write (D.q p.1.1 + D.shift L p.1.1 (R₀.arrive R₁ U p)) := by
  have ht : Tendsto (fun p : Ends => ((p.1.1,U.δ p.1),p.2)) (trials ×ˢ 𝓝 0)
      (Tame.Preparation.box tiny Space ×ˢ 𝓝 0) :=
    ((tendsto_fst.comp tendsto_fst).prodMk
      ((trial_zero U.analytic U.zero).comp tendsto_fst)).prodMk tendsto_snd
  exact ht.eventually R₁.flow

lemma arrive_x : ∀ᶠ p in 𝓝 (0:Knobs × ℝ),
    (R₀.arrive R₁ U ((0,p.1),p.2)).1 = p.1.2 := by
  have ht : Tendsto (fun p : Knobs × ℝ => ((0:ℝ),p.1)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto
  have hv := U.analytic.continuousAt.tendsto.comp ht
  rw [U.zero] at hv
  filter_upwards [(hv.prodMk_nhds continuousAt_snd.tendsto).eventually R₁.first,
    continuousAt_fst.tendsto.eventually U.face] with p hp hh
  simp only [Function.comp_apply] at hp
  rw [arrive,hp,hh]
  rfl

lemma arrive_yz (hy : R₀.Y₀ = R₁.Y₀) : ∀ᶠ p in 𝓝 (0:Knobs × ℝ), p.1.2 = 0 →
    R₀.arrive R₁ U ((0,p.1),p.2) =
      (0,R₁.Y₀*(p.1.1+p.2),R₀.height*liftHeight J.key.2 p.1.1 +
        R₁.height*(liftHeight J'.key.2 (p.1.1+p.2)-liftHeight J'.key.2 p.1.1)) := by
  have ht : Tendsto (fun p : Knobs × ℝ => ((0:ℝ),p.1)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto
  have hv := U.analytic.continuousAt.tendsto.comp ht
  rw [U.zero] at hv
  filter_upwards [(hv.prodMk_nhds continuousAt_snd.tendsto).eventually R₁.law,
    continuousAt_fst.tendsto.eventually U.face] with p hp hh h₀
  apply hp
  simp only [Function.comp_apply,hh,down,up,hy,h₀]

end Extension
end Spot
end FastSector

end STLC3
