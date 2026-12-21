/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RaySecant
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


def graph (F : Frame) (a : ℝ) (f : ℝ → ℝ) (r : ℝ) := point F a (r,f r)

def normal (F : Frame) (b : ℝ) : Axis := F.Z - b • Y F

lemma normal_apply (F : Frame) (b : ℝ) (v : State) :
    normal F b v = F.Z v - b*Y F v := rfl

def residue (F : Frame) (a : ℝ) (f : ℝ → ℝ) (V : Field) (r : ℝ) :=
  normal F (deriv f r) (V (graph F a f r))

lemma tangent_split (h : T F a p = 0) (b : ℝ) :
    p - Y F p • point F a (1,b) = normal F b p • F.vertical 1 := by
  have hz : F.vertical 1 = includeRay F a (0,1) := by
    simp [include_eq,point]
  rw [hz,← include_eq,← map_smul,← map_smul,sub_eq_iff_eq_add,← map_add,include_eq]
  have he : normal F b p • ((0,1) : ℝ × ℝ) + Y F p • (1,b) = project F p := by
    ext <;> simp [project_eq,coord,normal_apply]
    ring
  rw [he,restore h]

lemma graph_limit (F : Frame) (a : ℝ) (hf : Puiseux f) :
    Tendsto (graph F a f) (𝓝[>] 0) (𝓝 0) := by
  have ht := (point_analytic F a).continuousAt.tendsto
  rw [point_zero] at ht
  exact ht.comp ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).prodMk_nhds hf.limit)

namespace Shape
variable (S) (F : Frame) (a : ℝ)

def plot (z : ℝ × ℝ) := z.1^S.d • point F a (1+z.2,S.G z)

lemma plot_analytic : AnalyticAt ℝ (S.plot F a) 0 :=
  ((analytic_fst _).fun_pow _).fun_smul
    (((includeRay F a).analyticAt _).comp
      ((analyticAt_const.fun_add (analytic_snd _)).prod S.regular))

@[simp] lemma plot_zero : S.plot F a 0 = 0 := by simp [plot,zero_pow S.pos.ne']

lemma plot_tends : Tendsto (S.plot F a) (𝓝 0) (𝓝 0) := by
  simpa using (S.plot_analytic F a).continuousAt.tendsto

lemma plot_eq :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), 0 < z.1 → S.plot F a z = graph F a f (z.1^S.d*(1+z.2)) := by
  filter_upwards [S.eq] with z hz hp
  rw [graph,hz hp,plot,← include_eq,← map_smul]
  rfl

lemma plot_center : ∀ᶠ s in 𝓝[>] (0:ℝ), S.plot F a (s,0) = graph F a f (s^S.d) := by
  filter_upwards [(Division.slice (S.plot_eq F a)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hp
  simpa using hs.self_of_nhds hp

lemma plot_deriv :
    ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt (fun u => S.plot F a (s,u))
      (s^S.d • point F a (1,deriv f (s^S.d))) 0 := by
  filter_upwards [S.slope,(Division.slice_analytic S.regular).filter_mono nhdsWithin_le_nhds]
    with s hs ha
  rw [hs.2]
  exact ((includeRay F a).hasFDerivAt.comp_hasDerivAt 0
    (((hasDerivAt_id' (0:ℝ)).const_add 1).prodMk ha.differentiableAt.hasDerivAt)).const_smul (s^S.d)

lemma deriv_limit : Tendsto (fun s => deriv f (s^S.d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B⟩ := secant_exists S
  have ht := B.regular.continuousAt.tendsto
  rw [B.origin] at ht
  exact (ht.comp ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)).congr' B.slope

end Shape

end Cut
end System
end STLC3
