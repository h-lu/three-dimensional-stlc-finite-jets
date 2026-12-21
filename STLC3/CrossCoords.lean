/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WalkSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Crossing
variable {a b t u v x y z T σ : ℝ} {g h p q : ℝ → ℝ} {s : Set ℝ}

open Turn
variable {F : Frame} {p₁ p₂ p₃ : State → ℝ} {π : State → Plane}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] Plane}
    {U V : E → ℝ} {e : E}

lemma radial_same (h : AnalyticAt ℝ g 0) (hz : g 0 = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial g s ≠ 0 → 0 < g s * radial g s := by
  by_cases he : ∀ᶠ s in 𝓝 (0:ℝ), g s = 0
  · filter_upwards [radial_null (he.filter_mono nhdsWithin_le_nhds)] with s hs hn
    exact (hn hs).elim
  obtain ⟨k,v,hv,hk⟩ := Leading.exists_of_nonzero h he
  have hp : 0 < k := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    obtain ⟨u,_,rfl,hh⟩ := hk
    exact hv (by simpa [hz] using hh.self_of_nhds.symm)
  have hh : 0 < v • ((k:ℝ) • v) := by
    rw [smul_eq_mul,smul_eq_mul,mul_left_comm]
    exact mul_pos (by positivity) (mul_self_pos.mpr hv)
  exact ((hk.smul (hk.euler hp)).pos hh).mono fun _ h _ => h

def plane (U V : E → ℝ) (e : E) := U e • basis 0 + V e • basis 1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma plane_fst (U V : E → ℝ) (e : E) : plane U V e 0 = U e := by
  simp [plane,basis]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma plane_snd (U V : E → ℝ) (e : E) : plane U V e 1 = V e := by
  simp [plane,basis]

lemma plane_an (h : AnalyticAt ℝ U e) (h' : AnalyticAt ℝ V e) :
    AnalyticAt ℝ (plane U V) e :=
  (h.fun_smul analyticAt_const).fun_add (h'.fun_smul analyticAt_const)

lemma plane_deriv (h : AnalyticAt ℝ U e) (h' : AnalyticAt ℝ V e) (u : E) :
    fderiv ℝ (plane U V) e u = plane (fderiv ℝ U e) (fderiv ℝ V e) u := by
  have hd := (h.differentiableAt.hasFDerivAt.smul_const (basis 0)).add
    (h'.differentiableAt.hasFDerivAt.smul_const (basis 1))
  exact congrArg (fun L : E →L[ℝ] Plane => L u) hd.fderiv

def row (F : Frame) (p : State → ℝ) : Plane →L[ℝ] ℝ := (fderiv ℝ p 0).comp F.horizontal

def wedge (F : Frame) (p q : State → ℝ) :=
  row F p (basis 0) * row F q (basis 1) - row F q (basis 0) * row F p (basis 1)

structure Level (F : Frame) (p : State → ℝ) : Prop where
  analytic : AnalyticAt ℝ p 0
  zero : p 0 = 0
  flat : fderiv ℝ p 0 (F.point 0 1) = 0

lemma Level.flat_pair (h : Level F p₁) (h' : Level F p₂) :
    fderiv ℝ (plane p₁ p₂) 0 (F.point 0 1) = 0 := by
  rw [plane_deriv h.analytic h'.analytic,plane,h.flat,h'.flat,zero_smul,zero_smul,zero_add]

lemma Level.area_pair (h : Level F p₁) (h' : Level F p₂) :
    area F (fderiv ℝ (plane p₁ p₂) 0) = wedge F p₁ p₂ := by
  simp only [area,jac,det,ContinuousLinearMap.comp_apply,plane_deriv h.analytic h'.analytic,
    plane_fst,plane_snd]
  rfl

lemma Level.normal_sign (h : Level F p₁) (h' : Level F p₂) {Q : ℝ → State} {W : Field}
    (ha : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), p₂ (Q t) = 0)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ * projected (plane p₁ p₂) Q W t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ * p₁ (Q t) * fderiv ℝ p₂ (Q t) (W (Q t)) := by
  have ht := ha.continuousAt.tendsto
  rw [hz] at ht
  have hj := (plane_an h.analytic h'.analytic).comp_of_eq ha hz
  have hh (i : Fin 2) := radial_map (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) hj
  have hc (i : Fin 2) (y : Plane) : (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y = y i := rfl
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ),
      radial (p₁ ∘ Q) t = radial (plane p₁ p₂ ∘ Q) t 0 := by
    simpa only [hc,Function.comp_apply,plane_fst] using! hh 0
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ),
      radial (p₂ ∘ Q) t = radial (plane p₁ p₂ ∘ Q) t 1 := by
    simpa only [hc,Function.comp_apply,plane_snd] using! hh 1
  have hr := radial_same (h.analytic.comp_of_eq ha hz)
    (show p₁ (Q 0) = 0 by rw [hz,h.zero])
  filter_upwards [hp,hr,radial_null (f := p₂ ∘ Q) he,
    h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
    (ht.eventually (h.analytic.eventually_analyticAt.and h'.analytic.eventually_analyticAt)).filter_mono
      nhdsWithin_le_nhds] with t hp hr hn h₁ h₂ ht
  rw [projected,det,← h₁,← h₂,hn,zero_mul,sub_zero,plane_deriv ht.1 ht.2,plane_snd,
    mul_left_comm] at hp
  have hs := Turn.same_sign (hr (left_ne_zero_of_mul hp.ne')) hp
  rw [mul_assoc,mul_left_comm]
  exact hs

end Crossing
end STLC3
