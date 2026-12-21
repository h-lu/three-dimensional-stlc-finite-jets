/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowScaledLocal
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}

local notation "Ψ" => world (w := w) (L := L) (C := C)
local notation "δ₀" => V.δ w i

variable {A} {B : BoxTime → Space} {Φ : ℝ → Space → Space}

variable {D₁ : BoxTime → Space} {t : ℝ}

structure Carries (A : C.Model w 0 L i) (Φ : ℝ → Space → Space) (p : Space)
    (a : ℝ) (B : BoxTime → Space) : Prop where
  smooth : AnalyticAt ℝ B ((0,p),a)
  exact : Lifts C w L i a p B
  face : ∀ᶠ z in 𝓝 (p,a), B ((0,z.1),z.2) = Φ z.2 z.1

lemma Explicit.local_flow (e : A.Explicit Φ) (p : Space) : ∃ B, A.Carries Φ p 0 B := by
  obtain ⟨B,hB⟩ := A.solution p
  exact ⟨B,hB.analytic,hB.exact,hB.face e⟩

namespace Carries
variable (h : A.Carries Φ p a B)
include h

lemma value : B ((0,p),a) = Φ a p := h.face.self_of_nhds

lemma near : ∀ᶠ z in 𝓝 (p,a), A.Carries Φ z.1 z.2 B := by
  have ht : Tendsto (fun z : Space × ℝ => (((0:ℝ),z.1),z.2)) (𝓝 (p,a)) (𝓝 ((0,p),a)) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have he := h.exact
  unfold Lifts at he
  filter_upwards [ht.eventually h.smooth.eventually_analyticAt,ht.eventually
    he.eventually_nhds,h.face.eventually_nhds] with z ha hb hc
  exact ⟨ha,hb,hc⟩

lemma next (e : A.Explicit Φ) (hd : 0 < δ₀)
    (d : A.Carries Φ (Φ a p) (t-a) D₁) : ∃ R, A.Carries Φ p t R := by
  let I := fun z : BoxTime => (z.1,a)
  let J := fun z : BoxTime => ((z.1.1,B (I z)),z.2-a)
  have hi : AnalyticAt ℝ I ((0,p),t) := (analytic_fst _).prod analyticAt_const
  have hj : AnalyticAt ℝ J ((0,p),t) :=
    (((analytic_fst _).comp (analytic_fst _)).prod (h.smooth.comp_of_eq hi rfl)).prod
      ((analytic_snd _).fun_sub analyticAt_const)
  have he : J ((0,p),t) = ((0,Φ a p),t-a) := by simp [J,I,h.value]
  have hv := hj.continuousAt.tendsto
  rw [he] at hv
  refine ⟨D₁ ∘ J,d.smooth.comp_of_eq hj he,?_,?_⟩
  · let U := fun z : BoxTime =>
      (z.1.1^δ₀*a,z.1.1^δ₀*(z.2-a),Ψ z.1)
    have hu : Tendsto U (𝓝 ((0,p),t)) (𝓝 0) := by
      have hx := (world_small (w := w) (C := C) (w.ypos.trans_le A.basic) p).comp
        (continuousAt_fst (p := (((0:ℝ),p),t))).tendsto
      have hp : Tendsto (fun z : BoxTime => z.1.1^δ₀) (𝓝 ((0,p),t)) (𝓝 0) := by
        simpa [zero_pow hd.ne'] using
          (continuousAt_fst.comp (continuousAt_fst (p := (((0:ℝ),p),t)))).tendsto.pow δ₀
      simpa only [zero_mul] using! (hp.mul_const a).prodMk_nhds
        ((hp.mul (continuousAt_snd.tendsto.sub_const a)).prodMk_nhds hx)
    unfold Lifts
    filter_upwards [hi.continuousAt.tendsto.eventually h.exact,hv.eventually d.exact,
      hu.eventually (X.evolve_add (corner_cube i))] with z h₁ h₂ h₃
    simp only [I,J,U,Function.comp_apply] at h₁ h₂ h₃ ⊢
    rw [h₂,h₁,← h₃,← mul_add,add_sub_cancel]
  let K := fun z : Space × ℝ => (Φ a z.1,z.2-a)
  have hk : Tendsto K (𝓝 (p,t)) (𝓝 (Φ a p,t-a)) :=
    ((e.smooth.tendsto (a,p)).comp
      (tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto)).prodMk_nhds
        (continuousAt_snd.tendsto.sub_const _)
  have hi' : Tendsto (fun z : Space × ℝ => (z.1,a)) (𝓝 (p,t)) (𝓝 (p,a)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [hi'.eventually h.face,hk.eventually d.face] with z h₁ h₂
  simp only [Function.comp_apply,I,J,K] at h₁ h₂ ⊢
  rw [h₁,h₂,e.add,add_sub_cancel]

end Carries
end Lens.Model
end FastSector

end STLC3
