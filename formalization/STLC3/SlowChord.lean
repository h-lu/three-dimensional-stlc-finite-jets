/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ImplicitColumns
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


abbrev Pair := ℝ × ℝ

lemma Ground.normalized (S : Ground F) :
    ∃ g : Pair → State, AnalyticAt ℝ g 0 ∧
      HasDerivAt (fun y => g (0,y)) S.axis 0 ∧
      ∀ᶠ z in 𝓝 (0:Pair), S.Q (z.1*(1+z.2)) = z.1^S.n • g z := by
  obtain ⟨U,hU,h₀,he⟩ := S.leading
  have hy : AnalyticAt ℝ (fun z : Pair => 1+z.2) 0 :=
    analyticAt_const.fun_add (analytic_snd _)
  have hx := (analytic_fst _).fun_mul hy
  have hx₀ : (0:Pair).1*(1+(0:Pair).2) = 0 := zero_mul _
  refine ⟨fun z => (1+z.2)^S.n • U (z.1*(1+z.2)),
    (hy.fun_pow _).fun_smul (hU.comp_of_eq hx hx₀),?_,?_⟩
  · have hd := ((hasDerivAt_id' (0:ℝ)).const_add 1).pow S.n
    simpa [axis,h₀] using hd.smul_const (U 0)
  have ht : Tendsto (fun z : Pair => z.1*(1+z.2)) (𝓝 0) (𝓝 0) :=
    hx₀ ▸ hx.continuousAt.tendsto
  filter_upwards [ht.eventually he] with z hz
  rw [hz,mul_pow,smul_smul]

/-- Divided difference at two independently varying relative
parameters. The derivative in the second coordinate is the Euler
leading vector, including the multiplicity of the arc. -/
theorem Ground.chord (S : Ground F) :
    ∃ J : Space → State, AnalyticAt ℝ J 0 ∧ J 0 = S.axis ∧
    ∀ᶠ z in 𝓝 (0:Space), S.Q (z.1*(1+z.2.1)) - S.Q (z.1*(1+z.2.2)) =
      (z.1^S.n*(z.2.1-z.2.2)) • J z := by
  obtain ⟨g,hg,hd,he⟩ := S.normalized
  obtain ⟨A,hA,h₀,h⟩ := factor_state hg
  have h₁ : Tendsto (fun z : Space => (z.1,z.2.1)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds continuousAt_snd.fst.tendsto
  have h₂ : Tendsto (fun z : Space => (z.1,z.2.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds continuousAt_snd.snd.tendsto
  refine ⟨fun z => A z 1,analytic_eval hA analyticAt_const,?_,?_⟩
  · change A 0 1 = _
    rw [h₀]
    exact hd.deriv
  filter_upwards [h,h₁.eventually he,h₂.eventually he] with z hz ha hb
  rw [ha,hb,← smul_sub,hz,mul_smul,← map_smul (A z) (z.2.1-z.2.2) (1:ℝ),smul_eq_mul,mul_one]

end Coupled
end STLC3
