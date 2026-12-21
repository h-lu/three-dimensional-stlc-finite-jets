/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowProfile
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

structure Extension (S : Spot) (L : ℕ) (J : Individual C i) where
  index : ℕ
  pos : 0 < index
  time : ℝ
  duration : C.l₀ i S ∼ₐ scalar tiny time * grain^index
  bounded : grain^index ≲ₐ C.l₀ i S
  Y₀ : ℝ
  positive : 0 < Y₀
  level : AtScale S.y (grain^(orderAt S.y)) Y₀
  height : ℝ
  amount : AtScale (J.amount S) (grain^L) height
  move : BoxTime → Space
  smooth : AnalyticAt ℝ move 0
  zero : move 0 = 0
  fixed : ∀ᶠ s in tiny, move ((s,0),0) = 0
  first : ∀ᶠ z in 𝓝 (0:Space × ℝ), (move ((0,z.1),z.2)).1 = z.1.1
  law : ∀ᶠ z in 𝓝 (0:Space × ℝ), ∀ v u : ℝ, z.1 = (0,Y₀*v,u) →
    move ((0,z.1),z.2) = (0,Y₀*(v+z.2),
      u+height*(liftHeight J.key.2 (v+z.2)-liftHeight J.key.2 v))
  flow : ∀ᶠ p in (Tame.Preparation.box tiny Space) ×ˢ 𝓝 (0:ℝ),
    X.evolve (corner_cube i) (p.1.1^index*(time*p.2))
      (C.write (S.q p.1.1+S.shift L p.1.1 p.1.2)) =
    C.write (S.q p.1.1+S.shift L p.1.1 (move p))

namespace Zoom
variable (Z : S.Zoom w L)
    {c : ℝ}

def advance (B : BoxTime → Space) (C : Lens V) (i : Label m) (p : BoxTime) :=
  B ((p.1.1,Z.q p.1.1+p.1.2),Z.step C i*p.2) - Z.q p.1.1

lemma advance_an (hb : AnalyticAt ℝ B ((0,Z.q 0),0)) (C : Lens V) (i : Label m) :
    AnalyticAt ℝ (Z.advance B C i) 0 := by
  have hs : AnalyticAt ℝ (fun p : BoxTime => p.1.1) 0 :=
    (analytic_fst _).comp (analytic_fst _)
  have hq := Z.analytic.comp_of_eq hs rfl
  exact (hb.comp_of_eq ((hs.prod (hq.fun_add ((analytic_snd _).comp (analytic_fst _)))).prod
    (analyticAt_const.fun_mul (analytic_snd _))) (by simp)).fun_sub hq

lemma advance_flow (hl : Lifts C w L i 0 (Z.q 0) B) :
    ∀ᶠ p in (Tame.Preparation.box tiny Space) ×ˢ 𝓝 (0:ℝ),
      X.evolve (corner_cube i) (p.1.1^(V.δ w i)*(Z.step C i*p.2))
        (C.write (S.q p.1.1+S.shift L p.1.1 p.1.2)) =
      C.write (S.q p.1.1+S.shift L p.1.1 (Z.advance B C i p)) := by
  let l := (Tame.Preparation.box tiny Space) ×ˢ 𝓝 (0:ℝ)
  have hs : Tendsto (fun p : BoxTime => p.1.1) l (tiny : Filter ℝ) := tendsto_fst.comp tendsto_fst
  have hu : Tendsto (fun p : BoxTime => p.1.2) l (𝓝 0) := tendsto_snd.comp tendsto_fst
  have hr : Tendsto (@Prod.snd (ℝ × Space) ℝ) l (𝓝 0) := tendsto_snd
  have hq := (Z.analytic.continuousAt.tendsto.comp (tiny_limit.comp hs)).add hu
  have ht := hr.const_mul (Z.step C i)
  rw [add_zero] at hq
  rw [mul_zero] at ht
  filter_upwards [(((tiny_limit.comp hs).prodMk_nhds hq).prodMk_nhds ht).eventually hl,
    hs.eventually Z.state] with p hp he
  simp only [Function.comp_apply,world,map_add] at hp
  rw [Z.fits.shift_eq,Z.fits.shift_eq,advance,map_sub,← he,add_sub_cancel]
  exact hp.symm

end Zoom
end Spot
end FastSector

end STLC3
