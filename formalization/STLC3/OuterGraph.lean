/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OuterDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

variable {R : Kernel}

lemma two_controls (hv : InCube v) (hq : Pointed Q) (ha : Density A) (hb : Density B)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), radial Q t =
      A t • X.vertex i (Q t) + B t • X.velocity v (Q t)) :
    ∃ P : X.Supply, P.Contains Q := by
  let u : Bool → Input m := fun b => if b then corner i else v
  let d : Bool → ℝ → ℝ := fun b => if b then A else B
  have hu (b) : InCube (u b) := by cases b; exact hv; exact corner_cube i
  have hw : Motion.Weighted X u Q d := by
    refine ⟨hq.known,hq.zero,?_,?_,?_⟩
    · intro b; cases b; exact hb.known; exact ha.known
    · intro b; cases b; exact hb.zero; exact ha.zero
    filter_upwards [he,ha.positive,hb.positive] with s hs h₁ h₂
    refine ⟨fun b => by cases b; exact h₂; exact h₁,?_⟩
    rw [Fintype.sum_bool]
    exact hs
  exact hw.supply hu

lemma push_coord {f : State → ℝ} (hq : Pointed Q) (hf : AnalyticAt ℝ f 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), f (Q t) = A t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ f (Q t) (radial Q t) = radial A t := by
  filter_upwards [radius_deriv hq.known hq.zero hf,right_open he] with t ht hh
  have h₀ : f ∘ Q =ᶠ[𝓝 t] A := hh
  rw [ht,radial,h₀.deriv_eq,← radial]

lemma graph_derivative (ha : Outer k C A H)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D.across v (A t,t,Singular.height H t) ∧
      HasDerivAt (Singular.height H)
        (D.climb v (A t,t,Singular.height H t) / D.across v (A t,t,Singular.height H t)) t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), radial (D.target A H) t =
      D.fastCost v A H t • X.vertex i (D.target A H t) +
        D.slowCost v A H t • X.velocity v (D.target A H t) := by
  have hq : Pointed (D.target A H) :=
    ⟨ha.target_known D,D.target_limit ha.close₀ ha.finite⟩
  have he := ha.triple.eventually D.inv.sections
  have ht := push_coord (A := A) hq D.Y.time (he.mono fun _ h => h.coords.1)
  have hx := push_coord (A := id) hq D.Y.axis (he.mono fun _ h => h.coords.2.1)
  have hz := push_coord (A := Singular.height H) hq D.Y.height (he.mono fun _ h => h.coords.2.2)
  have hv := (rate_analytic X i D.Y.time).continuousAt.tendsto.comp hq.zero
  filter_upwards [hf,he,ht,hx,hz,hq.zero.eventually D.Y.time.eventually_analyticAt,
    hq.zero.eventually D.Y.axis.eventually_analyticAt,hq.zero.eventually D.Y.height.eventually_analyticAt,
    hv.eventually_const_lt D.fast,hq.zero.eventually (D.axis.stationary D.Y.axis),
    hq.zero.eventually (D.level.stationary D.Y.height)] with t hf he ht hx hz h₁ h₂ h₃ hv h₄ h₅
  dsimp only [Function.comp_apply] at hv
  apply he.injective h₁.differentiableAt h₂.differentiableAt h₃.differentiableAt
  · erw [ht,map_add,map_smul,map_smul]
    change _ = D.fastCost v A H t * rate X i D.Y.T (D.target A H t) +
      D.slowCost v A H t * D.longitudinal v (A t,t,Singular.height H t)
    rw [fastCost,div_mul_cancel₀ _ hv.ne',sub_add_cancel]
  · erw [hx,map_add,map_smul,map_smul]
    change radial (id : ℝ → ℝ) t = D.fastCost v A H t * rate X i D.Y.A (D.target A H t) +
      D.slowCost v A H t * D.across v (A t,t,Singular.height H t)
    rw [h₄,mul_zero,zero_add,slowCost,div_mul_cancel₀ _ hf.1.ne']
    simp [radial]
  · erw [hz,map_add,map_smul,map_smul]
    change _ = D.fastCost v A H t * rate X i D.Y.Z (D.target A H t) +
      D.slowCost v A H t * D.climb v (A t,t,Singular.height H t)
    rw [h₅,mul_zero,zero_add,slowCost,radial,hf.2.deriv,smul_eq_mul]
    ring

theorem Outward.graph_supply (O : D.Outward v k c e) (hv : InCube v)
    (W : Wedge D v k c δ C M R) (ha : Outer k C A H) (hz : Actual R C M A H) :
    ∃ P : X.Supply, P.Contains (D.target A H) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), c/2*A t^k ≤ D.across v (A t,t,Singular.height H t) ∧
      D.climb v (A t,t,Singular.height H t) =
        row R t (H t) (A t) * D.across v (A t,t,Singular.height H t) := by
    filter_upwards [W.link,ha.region O.pos W.positive,ha.bound] with t ht hh hb
    exact ht _ hh _ (abs_le.mp hb)
  have hs := slow_density ha O.rise (he.mono fun _ h => h.1)
  apply two_controls hv ⟨ha.target_known D,D.target_limit ha.close₀ ha.finite⟩
    (fast_density O.rest O.pos ha hs) hs
  apply graph_derivative ha
  filter_upwards [he,ha.pos,hz.solves] with t ht hp hz
  have h₀ := O.rise
  have hy := lt_of_lt_of_le (by positivity) ht.1
  rw [ht.2,mul_div_cancel_right₀ _ hy.ne']
  exact ⟨hy,hz.2.1⟩

end Channel
end MonotoneChart
end STLC3
