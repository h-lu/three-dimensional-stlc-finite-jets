/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Sweep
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}


def Tangent (F : Frame) (a : ℝ) (f : ℝ → ℝ) (p : ℝ → State) :=
  Tendsto (fun y => (f y)⁻¹ • p y) (𝓝[>] (0:ℝ)) (𝓝 (point F a (1,0)))

namespace Tangent

lemma small (h : Tangent F a f p') (hf : Zoom f) :
    Tendsto p' (𝓝[>] 0) (𝓝 0) := by
  have ht := hf.small.smul h
  rw [zero_smul] at ht
  apply ht.congr'
  filter_upwards [hf.pos] with y hy
  exact smul_inv_smul₀ hy.ne' _

lemma axis (h : Tangent F a f p') (B : Axis) :
    Tendsto (fun y => B (p' y)/f y) (𝓝[>] (0:ℝ)) (𝓝 (B (point F a (1,0)))) := by
  simpa [Function.comp_def,div_eq_inv_mul] using (B.continuous.tendsto _).comp h

lemma reparam (h : Tangent F a f p') (hg : Zoom g)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), f (g y) = y) :
    Tangent F a id (fun y => p' (g y)) := by
  apply (h.comp hg.tends).congr'
  filter_upwards [he] with y he
  simp only [Function.comp_apply,he,id_eq]

lemma analytic (h : Tangent F a f p') (hf : Zoom f)
    {G : State → State} (ha : AnalyticAt ℝ G 0) (hz : G 0 = 0)
    (he : fderiv ℝ G 0 (point F a (1,0)) = point F a (1,0)) :
    Tangent F a f (fun y => G (p' y)) := by
  obtain ⟨J,hJ,hJ₀,hg⟩ := Average.factor ha
  have ht : Tendsto (fun y => (p' y,(0:State))) (𝓝[>] 0) (𝓝 0) :=
    (h.small hf).prodMk_nhds tendsto_const_nhds
  have hv := (hJ.continuousAt.tendsto.comp ht).prodMk_nhds h
  have hb := (analytic_eval (analytic_fst _) (analytic_snd _)).continuousAt.tendsto.comp hv
  change Tendsto _ _ (𝓝 (J 0 (point F a (1,0)))) at hb
  rw [hJ₀,he] at hb
  apply hb.congr'
  filter_upwards [ht.eventually hg] with y hy
  simp only [hz,sub_zero] at hy
  simp only [Function.comp_apply,map_smul,hy]

lemma foot (h : Tangent F a f p') (hf : Zoom f) (D : Transit X (T F a) i) :
    Tangent F a f (fun y => D.foot (p' y)) :=
  h.analytic hf D.foot_regular D.foot_zero (D.foot_deriv (point_T ..))

lemma anchor (h : Tangent F a id p') (hk : one.Tuple p') (D : Transit X (T F a) i) :
    Anchor F a (fun y => D.foot (p' y)) := by
  have hf : Zoom id := ⟨identity,tendsto_id⟩
  have hv := h.foot hf D
  have hy := hv.axis (Y F)
  have hz := hv.axis F.Z
  rw [point_Y] at hy
  rw [point_Z] at hz
  exact ⟨hk.apply (h.small hf) D.foot_regular,(h.small hf).eventually D.foot_section,hy,hz⟩

lemma close (h : Tangent F a f p') (he : Tendsto (fun y => ‖q' y-p' y‖/f y)
    (𝓝[>] (0:ℝ)) (𝓝 0)) (hf : Zoom f) : Tangent F a f q' := by
  have ht : Tendsto (fun y => (f y)⁻¹ • (q' y-p' y)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply he.congr'
    filter_upwards [hf.pos] with y hy
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hy.le,div_eq_inv_mul]
  simpa only [Tangent,smul_sub,sub_add_cancel,zero_add] using ht.add h

end Tangent

end Cut
end System
end STLC3
