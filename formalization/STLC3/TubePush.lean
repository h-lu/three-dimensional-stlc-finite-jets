/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

namespace Tube
variable (G : Tube B)

abbrev Start := ℝ × State

def start (z : Box) : Start := (z.2.2.2,G.base z.1 z.2)
def dflow (X : System m) (hu : InCube u) := fderiv ℝ (Function.uncurry (X.evolve hu))
def K (x : State) (z : Box) := dflow X B.cube (G.start z) (0,x)

lemma start_an : AnalyticAt ℝ G.start 0 :=
  ((analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _))).prod G.base_an
lemma start_zero : G.start 0 = 0 := Prod.ext rfl G.base_zero
lemma start_tends : Tendsto G.start (𝓝 0) (𝓝 0) := by
  simpa [G.start_zero] using G.start_an.continuousAt.tendsto

lemma K_an (x : State) : AnalyticAt ℝ (G.K x) 0 :=
  analytic_eval ((X.evolve_analytic B.cube).fderiv.comp_of_eq G.start_an G.start_zero)
    analyticAt_const

lemma K_zero (x : State) : G.K x 0 = x := by
  have ho := (X.evolve_analytic B.cube).differentiableAt.hasFDerivAt
  have hi : HasDerivAt (fun t : ℝ => ((0:ℝ),t • x)) (0,x) 0 :=
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const x)
  have hd := ho.comp_hasDerivAt_of_eq 0 hi (by simp; rfl)
  have he : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa using he.continuousAt.tendsto
  rw [K,G.start_zero]
  apply hd.unique
  exact he.congr_of_eventuallyEq ((ht.eventually X.evolve_zero_time).mono fun _ h => h _)

lemma dflow_first (X : System m) (hu : InCube u) :
    ∀ᶠ p in 𝓝 (0:Start), dflow X hu p (1,0) = X.velocity u (X.evolve hu p.1 p.2) := by
  filter_upwards [(X.evolve_analytic hu).eventually_analyticAt,X.evolve_deriv hu] with p ha h
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).unique h

def E (z : Box) := X.velocity u (G.map z.1 z.2)
def T (z : Box) := z.1^B.l • G.K G.j z
def Z (z : Box) := z.1^B.l • G.K (F.point 0 1) z

/-- The differential is expressed in the order E, transverse, vertical,
whereas the coordinates of the comparison lemma are time, height, move. -/
structure Columns (G : Tube B) (z : Box) : Prop where
  existsAt : DifferentiableAt ℝ (G.map z.1) z.2
  formula : ∀ w : Space, fderiv ℝ (G.map z.1) z.2 w =
    combine (G.E z) (G.T z) (G.Z z) (w.2.2,w.1,w.2.1)

theorem columns : ∀ᶠ z in 𝓝 (0:Box), G.Columns z := by
  filter_upwards [G.start_tends.eventually (X.evolve_analytic B.cube).eventually_analyticAt,
    G.start_tends.eventually (dflow_first X B.cube)] with z h he
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := z.2)
  have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)
  have hc := hasFDerivAt_fst.comp z.2 hb
  have hd := hasFDerivAt_snd.comp z.2 hb
  have hi := hd.prodMk ((((ha.smul_const G.j).add
    (hc.smul_const (F.point 0 1))).const_smul (z.1^B.l)).const_add (S.Q z.1))
  have hj := h.differentiableAt.hasFDerivAt.comp z.2 hi
  refine ⟨hj.differentiableAt,fun w => ?_⟩
  refine (congrArg (fun L : Space →L[ℝ] State => L w) hj.fderiv).trans ?_
  change dflow X B.cube (G.start z)
    (w.2.2,z.1^B.l • (w.1 • G.j + w.2.1 • F.point 0 1)) = _
  have hw : (w.2.2,z.1^B.l • (w.1 • G.j + w.2.1 • F.point 0 1)) =
      w.2.2 • ((1,0):Start) + w.1 • z.1^B.l • ((0,G.j):Start) +
      w.2.1 • z.1^B.l • ((0,F.point 0 1):Start) := by
    apply Prod.ext
    · simp
    · simp [smul_add,smul_comm (z.1^B.l)]
  rw [hw,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_smul,he]
  rfl

end Tube
end Coupled
end STLC3
