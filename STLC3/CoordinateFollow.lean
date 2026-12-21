/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateLane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

structure Pointed (Q : ℝ → State) : Prop where
  known : one.Tuple Q
  zero : Tendsto Q (𝓝[>] 0) (𝓝 0)

structure Density (α : ℝ → ℝ) : Prop where
  known : one.known α
  zero : Tendsto α (𝓝[>] 0) (𝓝 0)
  positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ α t

lemma Density.mul (h : Density α) (hb : FiniteGerm β)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ β t) :
    Density (fun t => α t*β t) := by
  obtain ⟨b,ht⟩ := hb.finite
  exact ⟨one.mul h.known hb.known,by simpa only [zero_mul] using! h.zero.mul ht,
    (h.positive.and hp).mono fun _ h => mul_nonneg h.1 h.2⟩

lemma Pointed.density (h : Pointed Q) (i : Label m) (hf : AnalyticAt ℝ f 0)
    (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < rate X i f (Q t) ∧ t ≤ rate X i f (Q t) * ρ t) :
    Density (fun t => t / rate X i f (Q t)) := by
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ t / rate X i f (Q t) := by
    filter_upwards [self_mem_nhdsWithin,hr] with t ht hs
    exact div_nonneg (le_of_lt ht) hs.1.le
  refine ⟨one.div identity (h.known.call h.zero (rate_analytic X i hf)),squeeze_zero' h₀ ?_ hρ,h₀⟩
  filter_upwards [hr] with t ht
  rw [div_le_iff₀ ht.1,mul_comm]
  exact ht.2

lemma Pointed.supply (h : Pointed Q) (ha : Density α) (hb : Density β)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), radial Q s =
      α s • X.vertex i (Q s) + β s • X.vertex j (Q s)) :
    ∃ D : X.Supply, D.Contains Q := by
  let v : Bool → Input m := fun b => if b then corner i else corner j
  let c : Bool → ℝ → ℝ := fun b => if b then α else β
  have hv (b) : InCube (v b) := by cases b; exact corner_cube j; exact corner_cube i
  have hw : Motion.Weighted X v Q c := by
    refine ⟨h.known,h.zero,?_,?_,?_⟩
    · intro b; cases b; exact hb.known; exact ha.known
    · intro b; cases b; exact hb.zero; exact ha.zero
    filter_upwards [he,ha.positive,hb.positive] with s hs h₁ h₂
    refine ⟨fun b => by cases b; exact h₂; exact h₁,?_⟩
    rw [Fintype.sum_bool]
    exact hs
  exact hw.supply hv

def Emits (X : System m) (i j : Label m) (Q : ℝ → State) (α β : ℝ → ℝ)
    (f : State → ℝ) (R : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), f (Q t) = R t ∧
    radial R t = α t * rate X i f (Q t) + β t * rate X j f (Q t)

lemma Emits.transport (h : Emits X i j Q α β f R) (hq : Pointed Q)
    (hf : AnalyticAt ℝ f 0) : ∀ᶠ t in 𝓝[>] (0:ℝ),
    fderiv ℝ f (Q t) (radial Q t) =
    fderiv ℝ f (Q t) (α t • X.vertex i (Q t) + β t • X.vertex j (Q t)) := by
  filter_upwards [radius_deriv hq.known hq.zero hf,right_open (h.mono fun _ he => he.1),h]
    with t ht hh he
  have h₀ : f ∘ Q =ᶠ[𝓝 t] R := hh
  rw [ht,radial,h₀.deriv_eq,← radial,he.2,map_add,map_smul,map_smul]
  rfl

lemma Pointed.lift (hq : Pointed Q) (ha : Density α) (hb : Density β)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Section Y I (t,A t,Z t) ∧ Q t = I (t,A t,Z t))
    (ht : Emits X i j Q α β Y.T id)
    (hx : Emits X i j Q α β Y.A A)
    (hz : Emits X i j Q α β Y.Z Z) :
    ∃ D : X.Supply, D.Contains Q := by
  apply hq.supply ha hb (i := i) (j := j)
  filter_upwards [hs,ht.transport hq Y.time,hx.transport hq Y.axis,hz.transport hq Y.height,
    hq.zero.eventually Y.time.eventually_analyticAt,hq.zero.eventually Y.axis.eventually_analyticAt,
    hq.zero.eventually Y.height.eventually_analyticAt] with t h ht hx hz h₁ h₂ h₃
  rw [h.2] at ht hx hz h₁ h₂ h₃ ⊢
  exact h.1.injective h₁.differentiableAt h₂.differentiableAt h₃.differentiableAt ht hx hz

end MonotoneChart
end STLC3
