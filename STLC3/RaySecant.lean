/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayShape
public import STLC3.SecondOrder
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

abbrev Triple := ℝ × ℝ × ℝ

def swap (z : Triple) : Triple := (z.1,z.2.2,z.2.1)

lemma swap_analytic : AnalyticAt ℝ swap 0 :=
  (analytic_fst _).prod (((analytic_snd _).comp (analytic_snd _)).prod
    ((analytic_fst _).comp (analytic_snd _)))

structure Secant (S : Shape f) where
  C : Triple → ℝ
  regular : AnalyticAt ℝ C 0
  sym : ∀ z, C z = C (swap z)
  eq : ∀ᶠ z in 𝓝 (0:Triple),
    S.G (z.1,z.2.1) - S.G (z.1,z.2.2) = (z.2.1-z.2.2) * C z

lemma secant_exists (S : Shape f) : Nonempty (Secant S) := by
  obtain ⟨J,hj,_,he⟩ := factor_state S.regular
  let K := fun z => J z 1
  have hk : AnalyticAt ℝ K 0 := analytic_eval hj analyticAt_const
  refine ⟨fun z => (K z + K (swap z)) * 2⁻¹,
    (hk.fun_add (hk.comp (f := swap) swap_analytic)).fun_mul analyticAt_const,
    fun z => by simp [swap,add_comm],?_⟩
  have h : ∀ᶠ z in 𝓝 (0:Triple),
      S.G (z.1,z.2.1) - S.G (z.1,z.2.2) = (z.2.1-z.2.2) * K z := by
    filter_upwards [he] with z hz
    rw [hz]
    exact (show J z (z.2.1-z.2.2) = (z.2.1-z.2.2) • J z 1 by rw [← map_smul,smul_eq_mul,mul_one])
  filter_upwards [h,swap_analytic.continuousAt.tendsto.eventually h] with z hz hr
  change S.G (z.1,z.2.2) - S.G (z.1,z.2.1) = (z.2.2-z.2.1) * K (swap z) at hr
  linarith only [hz,hr]

namespace Secant
variable (B : Secant S)

lemma diag :
    ∀ᶠ s in 𝓝 0, B.C (s,0,0) = deriv (fun t => S.G (s,t)) 0 := by
  let v := fun z : ℝ × ℝ => (z.1,z.2,(0:ℝ))
  have hv : AnalyticAt ℝ v 0 := (analytic_fst _).prod ((analytic_snd _).prod analyticAt_const)
  have hh := B.regular.comp (f := v) hv
  filter_upwards [Division.slice_analytic hh,
    Division.slice (hv.continuousAt.tendsto.eventually B.eq)] with s ha he
  have h : ∀ᶠ t in 𝓝 (0:ℝ), S.G (s,t) - S.G (s,0) = t • B.C (s,t,0) := by
    simpa [v] using he
  exact (Division.quotient (f := fun t => S.G (s,t)) ha h).1.symm

@[simp] lemma origin : B.C 0 = 0 := by
  have hz : (fun t => S.G (0,t)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := S.zero
  exact B.diag.self_of_nhds.trans (hz.deriv_eq.trans (deriv_const _ _))

lemma slope :
    ∀ᶠ s in 𝓝[>] (0:ℝ), B.C (s,0,0) = deriv f (s^S.d) := by
  filter_upwards [B.diag.filter_mono nhdsWithin_le_nhds,S.slope] with s he hh
  exact he.trans hh.2.symm

lemma stationary :
    ∀ᶠ s in 𝓝 0, ∀ c : ℝ, fderiv ℝ B.C (s,0,0) (0,c,-c) = 0 := by
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ),(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually B.regular.eventually_analyticAt] with s hs c
  let u := (s,(0:ℝ),(0:ℝ))
  let v := ((0:ℝ),c,-c)
  have h₁ := SecondOrder.along_deriv hs v
  have h₂ := SecondOrder.along_deriv hs (-v)
  have he : (fun t : ℝ => B.C (u+t • v)) = (fun t => B.C (u+t • -v)) := by
    funext t
    rw [B.sym (u+t • v)]
    simp [u,v,swap,Prod.smul_mk]
  rw [he] at h₁
  have h := h₁.unique h₂
  rw [map_neg] at h
  linarith only [h]

end Secant

end Cut
end System
end STLC3
