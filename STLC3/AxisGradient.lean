/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlaneGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Preparation
variable {p u : ℝ → ℝ} {c : ℝ} {k : ℕ} {M x y : Value tiny}


lemma eval_error (h : Leading k p c) (ht : Tendsto u (tiny : Filter ℝ) (𝓝 0)) :
    along tiny (p ∘ u) - scalar tiny c * (along tiny u)^k ≪ₐ (along tiny u)^k := by
  obtain ⟨g,hg,rfl,he⟩ := h
  have eq : along tiny (p ∘ u) = along tiny (g ∘ u) * (along tiny u)^k := by
    rw [mul_comm,← along_pow,← along_mul,along_eq]
    exact ht.eventually he
  rw [eq,← sub_mul]
  exact (scalar_limit (hg.continuousAt.tendsto.comp ht)).bounded _

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {f : Space → ℝ}
namespace Basic
variable (h : S.Basic)
include h


lemma along_x : Tendsto (fun s => (S.q s).1) (tiny : Filter ℝ) (𝓝 0) :=
  (continuous_fst.tendsto _).comp h.tends

lemma axis_gradient (hf : AnalyticAt ℝ f 0) :
    S.x*S.eval (grad f eX) -
      along tiny (fun s => radial (fun x => f (x,0)) (S.q s).1) ≲ₐ S.x*(|S.y|+|S.z|) := by
  have he : along tiny (fun s => radial (fun x => f (x,0)) (S.q s).1) =
      S.x * along tiny (fun s => grad f eX ((S.q s).1,0)) := by
    apply along_eq.mpr
    filter_upwards [(h.along_x.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ × ℝ)))).eventually
      hf.eventually_analyticAt] with s hs
    have ht : HasDerivAt (fun x : ℝ => (x,(0:ℝ × ℝ))) eX (S.q s).1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    change AnalyticAt ℝ f ((S.q s).1,0) at hs
    have hh := hs.differentiableAt.hasFDerivAt.comp_hasDerivAt (S.q s).1 ht
    exact congrArg ((S.q s).1 * ·) hh.deriv
  rw [he,← mul_sub]
  exact (h.off (grad_an hf _)).mul_left _

lemma axial_deriv (C : Lens V) (hr : AxisChoice.Ready F X) (ho : V.order i = some k) :
    along tiny (fun s => radial (fun x => C.f i (x,0)) (S.q s).1) -
      scalar tiny (k*C.side i k) * S.x^k ≪ₐ S.x^k := by
  have hl := (C.side_lead hr ho).2
  have ht : Leading k (radial (fun x => C.f i (x,0))) (k*C.side i k) := by
    rcases k.eq_zero_or_pos with rfl|hk
    · have ha : AnalyticAt ℝ (fun x => C.f i (x,0)) 0 :=
        (C.f_an i).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      simpa only [radial_zero,Nat.cast_zero,zero_mul] using! Leading.of_analytic (radial_analytic ha)
    exact hl.euler hk
  exact eval_error ht h.along_x

end Basic
end Spot
end FastSector

end STLC3
