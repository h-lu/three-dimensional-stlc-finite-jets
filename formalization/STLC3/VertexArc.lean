/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VertexKit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.MixedResidual

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

variable {M₁ M₂ : Move} {O : Outlet}

variable {H₀ : ContactSequence A'} {i₀ : ℕ} {A₀ : Study} {β₀ : ℚ}

variable {K J : Kit X Z}

lemma time_one (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) : x*t ∈ Icc 0 t :=
  ⟨mul_nonneg hx.1 ht,mul_le_of_le_one_left ht hx.2⟩

lemma time_diff (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    |(y-x)*t| ≤ t := by
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_of_le_one_left ht (abs_le.mpr ⟨by linarith only [hy.1,hx.2],
    by linarith only [hx.1,hy.2]⟩)

lemma slow_leg (hi : X.vertex i 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Transit.Param),
      ‖leg X i z-z.1‖ ≤ C*|z.2| * ‖z.1‖ := by
  let v := corner_cube i
  obtain ⟨C,hC,he⟩ := Average.mixed (X.evolve_analytic v)
  have ht : Tendsto (fun z : Transit.Param => ((z.2,z.1),(z.2,(0:State))))
      (𝓝 0) (𝓝 0) := by
    exact (show Continuous (fun z : Transit.Param => ((z.2,z.1),(z.2,(0:State))))
      by fun_prop).tendsto _
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually he,
    (continuousAt_fst (p := (0:Transit.Param))).tendsto.eventually X.evolve_zero_time,
    (continuousAt_snd (p := (0:Transit.Param))).tendsto.eventually (System.evolve_stationary v hi)]
    with z he hh hs
  simpa only [Function.uncurry_apply_pair,leg,v,hh,hs,X.evolve_zero,sub_self,sub_zero,
    norm_zero,zero_add,Real.norm_eq_abs,mul_assoc] using he

/-- A definable extension of a vertex arc beyond its used interval.
The extension plays no role in any of the flow identities. -/
structure VertexArc (X : System m) (i : Label m) (p : ℝ → State)
    (d τ : ℝ → ℝ) (z : ℝ → ℝ → State) : Prop where
  known : KnownCurve z
  start : Tendsto p (𝓝[>] 0) (𝓝 0)
  time : Tendsto τ (𝓝[>] 0) (𝓝 0)
  range : ∀ᶠ r in 𝓝[>] (0:ℝ), d r ∈ Icc 0 (τ r)
  eq : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, z r x = leg X i (p r,x*d r)

lemma uniform_leg {Q : Transit.Param → Prop} (hp : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto σ (𝓝[>] 0) (𝓝 0)) (hh : ∀ᶠ z in 𝓝 (0:Transit.Param), Q z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ σ r → Q (p' r,t) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hh
  filter_upwards [hp.norm.eventually_lt_const (by simpa using hδ : ‖(0:State)‖ < δ),
    hd.eventually_lt_const hδ] with r hp hd t ht
  apply hb
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  exact max_lt hp (ht.trans_lt hd)

lemma vertex_arc (X : System m) (i : Label m) (hp : one.Tuple p')
    (ht : Tendsto p' (𝓝[>] 0) (𝓝 0)) (hd : one.known σ)
    (hs : Tendsto τ (𝓝[>] 0) (𝓝 0)) (he : ∀ᶠ r in 𝓝[>] (0:ℝ), σ r ∈ Icc 0 (τ r)) :
    ∃ z, VertexArc X i p' σ τ z := by
  obtain ⟨G,hg,ha⟩ := analytic_germ (leg_analytic X i)
  refine ⟨fun r x => G (p' r,x*σ r),?_,ht,hs,he,?_⟩
  · intro β g K e h hK x hx
    exact hg K (Base.Tuple.prod (fun J => hK (hp J)) (K.tuple_scalar (K.mul hx (hK hd))))
  filter_upwards [he,uniform_leg ht hs ha] with r he hh x hx
  have hm := time_one hx he.1
  exact (hh _ (by rw [abs_of_nonneg hm.1]; exact hm.2.trans he.2)).symm

namespace VertexArc
variable (h : VertexArc X i p' σ τ p₀)
include h

lemma small : Confined 1 p₀ := by
  intro δ hδ
  have ht := (leg_analytic X i).continuousAt.tendsto.norm
  rw [leg_zero,norm_zero] at ht
  filter_upwards [h.eq,h.range,uniform_leg h.start h.time (ht.eventually_le_const hδ)]
    with r he hr hh x hx
  rw [Nat.cast_one] at hx
  rw [he x hx]
  have hm := time_one hx hr.1
  exact hh _ (by rw [abs_of_nonneg hm.1]; exact hm.2.trans hr.2)

lemma cont : ∀ᶠ r in 𝓝[>] (0:ℝ), ContinuousOn (p₀ r) (Icc (0:ℝ) 1) := by
  filter_upwards [h.eq,h.range,uniform_leg h.start h.time (leg_analytic X i).eventually_analyticAt]
    with r he hr hh
  refine ContinuousOn.congr (f := fun x => leg X i (p' r,x*σ r)) ?_ he
  intro x hx
  have hm := time_one hx hr.1
  exact ((hh (x*σ r) (by rw [abs_of_nonneg hm.1]; exact hm.2.trans hr.2)).continuousAt.comp (f := fun x => (p' r,x*σ r))
    (show ContinuousAt (fun x => (p' r,x*σ r)) x by fun_prop)).continuousWithinAt

end VertexArc

end Cut
end System
end STLC3
