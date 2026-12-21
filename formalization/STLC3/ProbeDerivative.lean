/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairProbe
import Mathlib.Tactic.Module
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

variable {s r b' : ℝ}


def sensitivity (F : Frame) (a : ℝ) (f : ℝ → ℝ) (V : Field) (r : ℝ) :=
  normal F (deriv f r) (fderiv ℝ V (graph F a f r) (F.vertical 1))

namespace Probe
variable (D : Probe F a f V W g)

lemma left_deriv (s : ℝ) : HasDerivAt (fun v => D.left (s,v)) (D.rate s) 0 := by
  simpa [left] using (hasDerivAt_id' (0:ℝ)).mul_const (D.rate s)

lemma input_deriv :
    ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt (fun v => D.input (s,v))
      (D.rate s • D.rad s • point F a (1,deriv f (D.rad s)),D.rad s) 0 := by
  filter_upwards [D.shape.plot_deriv F a] with s hs
  have hp : HasDerivAt (fun u => D.shape.plot F a (s,u))
      (D.rad s • point F a (1,deriv f (D.rad s))) (D.left (s,0)) := by
    rw [left_zero]
    exact hs
  have ht := (hasDerivAt_id' (0:ℝ)).const_mul (D.rad s)
  rw [mul_one] at ht
  exact (hp.scomp (h := fun v => D.left (s,v)) 0 (D.left_deriv s)).prodMk ht

lemma value_deriv :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (2:ℝ) • deriv (fun v => D.value (s,v)) 0 = D.rad s •
      (normal F (deriv f (D.rad s)) (V (D.center s)) •
        fderiv ℝ V (D.center s) (F.vertical 1) + W (D.center s)) := by
  have h : ∀ᶠ q in 𝓝 0, (∀ᶠ x in 𝓝 q, g (x,0) = V x) ∧ AnalyticAt ℝ g (q,0) ∧
      (2:ℝ) • deriv (fun t => g (q,t)) 0 = fderiv ℝ V q (V q) + W q ∧
        T F a (V q) = 0 := by
    filter_upwards [D.jet.base.eventually_nhds,Division.slice D.jet.analytic.eventually_analyticAt,
      D.jet.acc,D.tangent] with q hb ha hd ht
    exact ⟨hb,ha.self_of_nhds,hd,ht⟩
  filter_upwards [D.input_deriv,(D.center_tends.eventually h).filter_mono nhdsWithin_le_nhds]
    with s hd hh
  obtain ⟨hb,ha,hj,ht⟩ := hh
  have hg : HasFDerivAt g (fderiv ℝ g (D.center s,0)) (D.input (s,0)) := by
    rw [input_zero]
    exact ha.differentiableAt.hasFDerivAt
  have he := (hg.comp_hasDerivAt (f := fun v => D.input (s,v)) 0 hd).deriv
  change (2:ℝ) • deriv (g ∘ (fun v => D.input (s,v))) 0 = _
  rw [he,Division.split_deriv ha hb,smul_add,smul_comm (2:ℝ) (D.rad s),hj,
    map_smul,map_smul]
  have hs := congrArg (fderiv ℝ V (D.center s)) (tangent_split ht (deriv f (D.rad s)))
  rw [map_sub,map_smul,map_smul] at hs
  rw [← hs,rate]
  module

lemma ends_deriv :
    ∀ᶠ s in 𝓝 0, HasDerivAt (fun v => D.ends (s,v)) (0,-D.rate s,D.rate s) 0 := by
  filter_upwards [Division.slice_analytic D.value_analytic,D.value_zero] with s ha hz
  have hd := (D.left_deriv s).add ((hasDerivAt_id' (0:ℝ)).fun_mul
    ((Y F).hasFDerivAt.comp_hasDerivAt 0 ha.differentiableAt.hasDerivAt))
  rw [zero_mul,one_mul,add_zero,Function.comp_apply,hz,
    show D.rate s + Y F (V (D.center s)) = -D.rate s by rw [rate]; ring] at hd
  exact (hasDerivAt_const (0:ℝ) s).prodMk (hd.prodMk (D.left_deriv s))

lemma sec_deriv :
    ∀ᶠ s in 𝓝 0, HasDerivAt (fun v => D.sec.C (D.ends (s,v))) 0 0 := by
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ),(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually D.sec.regular.eventually_analyticAt,D.sec.stationary,
    D.ends_deriv] with s ha hs hd
  have he : HasFDerivAt D.sec.C (fderiv ℝ D.sec.C (s,0,0)) (D.ends (s,0)) := by
    rw [ends_zero]
    exact ha.differentiableAt.hasFDerivAt
  have h := hs (-D.rate s)
  rw [neg_neg] at h
  have hx := he.comp_hasDerivAt (f := fun v => D.ends (s,v)) 0 hd
  rw [h] at hx
  exact hx


lemma effect_deriv :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 2 * deriv (fun v => D.effect (s,v)) 0 =
      D.rad s * (residue F a f V (D.rad s) * sensitivity F a f V (D.rad s)
        + residue F a f W (D.rad s)) := by
  filter_upwards [D.value_deriv,D.sec.slope,D.center_eq,
    D.sec_deriv.filter_mono nhdsWithin_le_nhds,
    (Division.slice_analytic D.value_analytic).filter_mono nhdsWithin_le_nhds]
    with s hv hh he hd ha
  have ht := ha.differentiableAt.hasDerivAt
  have h := (F.Z.hasFDerivAt.comp_hasDerivAt 0 ht).sub
    (hd.mul ((Y F).hasFDerivAt.comp_hasDerivAt 0 ht))
  rw [zero_mul,zero_add,ends_zero,hh] at h
  let N := normal F (deriv f (D.rad s))
  have h' : HasDerivAt (fun v => D.effect (s,v))
      (N (deriv (fun v => D.value (s,v)) 0)) 0 := h
  rw [h'.deriv,← smul_eq_mul,← map_smul,hv,he,map_smul,map_add,map_smul]
  rfl

end Probe

end Cut
end System
end STLC3
