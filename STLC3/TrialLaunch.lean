/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialVertical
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

def lapse (s v : ℝ) := s^R₀.index*(R₀.time*v)
def up (p : Knobs) : Space := (0,R₀.Y₀*p.1,R₀.height*liftHeight J.key.2 p.1)
def down (p : Knobs) : Space := (p.2,(R₀.up p).2)

def opening : S.Shifted L R₀.up where
  δ p := R₀.move ((p.1,0),p.2.1)
  analytic := R₀.smooth.comp_of_eq (((analytic_fst _).prod analyticAt_const).prod
    ((analytic_fst _).comp (analytic_snd _))) rfl
  zero := R₀.zero
  base := R₀.fixed
  face := by
    have ht : Tendsto (fun p : Knobs => ((0:Space),p.1)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto
    filter_upwards [ht.eventually R₀.law] with p hp
    simpa only [zero_add,sub_zero,lift_zero] using!
      hp 0 0 (by simp [Prod.zero_eq_mk])

lemma launch :
    ∀ᶠ p in trials, X.evolve (corner_cube i) (R₀.lapse p.1 p.2.1) (C.write (S.q p.1)) =
      R₀.opening.state C p := by
  have ht : Tendsto (fun p : Trial => ((p.1,(0:Space)),p.2.1)) trials
      (Tame.Preparation.box tiny Space ×ˢ 𝓝 0) :=
    (tendsto_fst.prodMk tendsto_const_nhds).prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  filter_upwards [ht.eventually R₀.flow] with p hp
  have he : S.shift L p.1 0 = 0 := by simp [shift,Prod.zero_eq_mk]
  simpa only [he,add_zero] using! hp

lemma match_level {J' : Individual C j} (R₁ : D.Extension L J') (hb : S.Basic)
    (he : S.y ∼ₐ D.y) : R₀.Y₀ = R₁.Y₀ := by
  have hf := R₁.level
  rw [← orderAt_of_size he.size] at hf
  exact R₀.level.unique (hf.changed (he.error.trans (he.lower.trans hb.yr.2.2.1)))
    (pow_ne_zero _ grain_pos.ne')

lemma lapse_an (v : ℝ) : AnalyticAt ℝ (Function.uncurry R₀.lapse) (0,v) :=
  ((analytic_fst _).fun_pow _).fun_mul (analyticAt_const.fun_mul (analytic_snd _))

@[simp] lemma lapse_zero (v : ℝ) : R₀.lapse 0 v = 0 :=
  by rw [lapse,zero_pow R₀.pos.ne',zero_mul]

@[simp] lemma lapse_start (s : ℝ) : R₀.lapse s 0 = 0 := by simp [lapse]

end Extension
end Spot
end FastSector

end STLC3
