/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleAxis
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

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

variable {M₁ M₂ g₀ : Space → ℝ} {ψ : Space → Space} {Y₂ : ℝ × ℝ}
namespace Scale

def change (k : ℕ) (g : Space → ℝ) (p : Space) : Space :=
  (p.1*g p, (g p^k)⁻¹ • p.2)

def restore (k : ℕ) (g : Space → ℝ) (p w : Space) : Space :=
  (w.1 / g p, g p^k • w.2)

lemma change_near (k : ℕ) (ha : AnalyticAt ℝ g₀ 0) (hp : 0 < g₀ 0) :
    Tendsto (change k g₀) (𝓝 0) (𝓝 0) := by
  have h : AnalyticAt ℝ (change k g₀) 0 :=
    ((analytic_fst _).fun_mul ha).prod (((ha.fun_pow k).fun_inv
      (pow_ne_zero _ hp.ne')).fun_smul (analytic_snd _))
  simpa [change,Prod.zero_eq_mk] using h.continuousAt.tendsto

lemma restore_change (k : ℕ) (h : g₀ w ≠ 0) :
    restore k g₀ w (change k g₀ w) = w := by
  simp [restore,change,mul_div_cancel_right₀ _ h,smul_inv_smul₀ (pow_ne_zero k h)]

lemma change_restore (k : ℕ) {p : Space} (h : g₀ p ≠ 0) (he : restore k g₀ p w = p) :
    change k g₀ p = w := by
  have h₁ : w.1/g₀ p = p.1 := congrArg Prod.fst he
  have h₂ : g₀ p^k • w.2 = p.2 := congrArg Prod.snd he
  rw [change,← h₁,← h₂,div_mul_cancel₀ _ h,inv_smul_smul₀ (pow_ne_zero k h)]

structure UnitChange (k : ℕ) (g : Space → ℝ) (ψ : Space → Space) : Prop where
  factor : AnalyticAt ℝ g 0
  positive : 0 < g 0
  regular : AnalyticAt ℝ ψ 0
  zero : ψ 0 = 0
  right : ∀ᶠ w in 𝓝 (0:Space), change k g (ψ w) = w
  left : ∀ᶠ w in 𝓝 (0:Space), ψ (change k g w) = w

lemma exists_change (k : ℕ) (ha : AnalyticAt ℝ g₀ 0) (hp : 0 < g₀ 0) :
    ∃ ψ, UnitChange k g₀ ψ := by
  let H := fun z : Space × Space => z.2 - restore k g₀ z.2 z.1
  have hh := ha.comp (f := Prod.snd) (analytic_snd (0:Space × Space))
  have hf : AnalyticAt ℝ H 0 := (analytic_snd _).fun_sub
    ((((analytic_fst _).comp (analytic_fst _)).fun_div hh hp.ne').prod
      ((hh.fun_pow k).fun_smul ((analytic_snd _).comp (analytic_fst _))))
  obtain ⟨u,hu,hu₀,hr,hl⟩ := implicit_id hf (Eventually.of_forall fun p => by
    simp [H,restore,← Prod.zero_eq_mk])
  let ψ := fun w : Space => u (w,0)
  have hψ : AnalyticAt ℝ ψ 0 := hu.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have h₀ : ψ 0 = 0 := hu₀
  have ht : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa [h₀] using hψ.continuousAt.tendsto
  have hn := ha.continuousAt.eventually_ne hp.ne'
  refine ⟨ψ,ha,hp,hψ,h₀,?_,?_⟩
  · have hv : Tendsto (fun w : Space => (w,(0:Space))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hv.eventually hr,ht.eventually hn] with w he hh
    exact change_restore k hh (sub_eq_zero.mp he).symm
  have hv : Tendsto (fun w => (change k g₀ w,w)) (𝓝 0) (𝓝 0) :=
    (change_near k ha hp).prodMk_nhds tendsto_id
  filter_upwards [hv.eventually hl,hn] with w he hh
  simp only [H,restore_change k hh,sub_self] at he
  exact he

lemma UnitChange.tends (h : UnitChange k g₀ ψ) : Tendsto ψ (𝓝 0) (𝓝 0) := by
  simpa [h.zero] using h.regular.continuousAt.tendsto

end Scale
end Twin
end MonotoneChart
end STLC3
