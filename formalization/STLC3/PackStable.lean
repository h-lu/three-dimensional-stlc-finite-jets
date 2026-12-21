/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrackCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Pack
variable {P : Pack E} {j : Label m}

variable {B : Pack H} {x y z x' y' z' : State} {ε η δ t r w : ℝ}

def Stable (P : Pack E) (t δ : ℝ) :=
  ∀ p ∈ P.box, ∀ x y : State, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
    ‖P.eval ((t,p),x) - P.eval ((t,p),y)‖ ≤ 2*‖x-y‖

lemma stable (P : Pack E) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), P.Stable t δ := by
  have hh : ∀ᶠ z in 𝓝 (0:ℝ × State × State), ∀ q ∈ P.box,
      ‖P.eval ((z.1,q),z.2.1) - P.eval ((z.1,q),z.2.2)‖ ≤ 2*‖z.2.1-z.2.2‖ := by
    apply tube (P := fun z : (ℝ × State × State) × E =>
      ‖P.eval ((z.1.1,z.2),z.1.2.1) - P.eval ((z.1.1,z.2),z.1.2.2)‖ ≤
        2*‖z.1.2.1-z.1.2.2‖) P.compact
    intro p hp
    let f := fun z : (ℝ × E) × State => P.eval ((z.1.1,p+z.1.2),z.2)
    have hf : AnalyticAt ℝ f 0 := by
      have h₁ := analytic_fst (0:(ℝ × E) × State)
      apply (P.analytic p hp).comp_of_eq (f := fun z : (ℝ × E) × State =>
        ((z.1.1,p+z.1.2),z.2))
      · exact (((analytic_fst _).comp h₁).prod
          (analyticAt_const.fun_add ((analytic_snd _).comp h₁))).prod (analytic_snd _)
      simp
    have he : (fun x => f (0,x)) =ᶠ[𝓝 0] id := by simpa [f,EventuallyEq] using P.base p hp
    obtain ⟨J,hJ,h₀,hj⟩ := factor_state hf
    rw [he.fderiv_eq,fderiv_id] at h₀
    have h₂ : ‖J 0‖ < 2 := by rw [h₀,ContinuousLinearMap.norm_id]; norm_num
    let W := fun z : (ℝ × State × State) × E => ((z.1.1,z.2-p),z.1.2)
    have hw : Tendsto W (𝓝 (0,p)) (𝓝 0) := by
      have h := (show Continuous W by unfold W; fun_prop).tendsto (0,p)
      rw [show W (0,p) = 0 from Prod.ext (Prod.ext rfl (sub_self _)) rfl] at h
      exact h
    filter_upwards [hw.eventually hj,hw.eventually
      (hJ.continuousAt.tendsto.norm.eventually_le_const h₂)] with z he hb
    simp only [W,f,add_sub_cancel] at he
    rw [he]
    exact ((J (W z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨_,half_pos hδ,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht p hp x y hx hy
  refine hb (a := (t,x,y)) ?_ p hp
  rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht.1]
  exact max_lt ht.2 ((max_le hx hy).trans_lt (half_lt_self hδ))

def Pass (P : Pack E) (t : ℝ) (x y : State) (ε : ℝ) :=
  ∃ p ∈ P.box, ‖P.eval ((t,p),x)-y‖ ≤ ε

lemma Pass.enlarge (h : P.Pass t x y ε) (he : ε ≤ η) : P.Pass t x y η := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,h.trans he⟩

lemma Pass.target (h : P.Pass t x y ε) (he : ‖y-z‖ ≤ η) : P.Pass t x z (ε+η) := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,(norm_sub_le_norm_sub_add_norm_sub _ y z).trans (add_le_add h he)⟩

lemma Pass.seq (h : P.Pass t x y ε) (h' : B.Pass t y z η)
    (hb : B.Stable t δ) (hy : ‖y‖ ≤ δ/2) (he : ε ≤ δ/2) :
    (P.seq B).Pass t x z (2*ε+η) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨b,hb',h'⟩ := h'
  let u := P.eval ((t,p),x)
  have hu : ‖u‖ ≤ δ := by linarith only [norm_le_norm_sub_add u y,show ‖u-y‖ ≤ ε from h,hy,he]
  have ha := hb b hb' u y hu (by linarith only [hy,norm_nonneg y])
  refine ⟨(p,b),⟨hp,hb'⟩,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (B.eval ((t,b),y)) z).trans
    (add_le_add (ha.trans (mul_le_mul_of_nonneg_left h zero_le_two)) h')

end Pack
end System
end STLC3
