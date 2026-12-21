/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AdjointProduct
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

variable {f : Space → ℝ} {q : Space} {v₀ : Space}

lemma grad_an (hf : AnalyticAt ℝ f q) (v : Space) : AnalyticAt ℝ (grad f v) q :=
  analytic_eval hf.fderiv analyticAt_const

def ground (f : Space → ℝ) (p : ℝ × ℝ) := f (p.1,p.2,0)

lemma ground_an (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (ground f) 0 :=
  hf.comp_of_eq ((analytic_fst _).prod ((analytic_snd _).prod analyticAt_const)) rfl

lemma ground_deriv {p : ℝ × ℝ} (hf : AnalyticAt ℝ f (p.1,p.2,0)) (u : ℝ × ℝ) :
    fderiv ℝ (ground f) p u = fderiv ℝ f (p.1,p.2,0) (u.1,u.2,0) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ)).prodMk (hasFDerivAt_const (0:ℝ) p))
  exact DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.comp p h).fderiv _

lemma vector_deriv (q : Space) (hf : AnalyticAt ℝ (C.u i) q)
    (hg : AnalyticAt ℝ (C.f i) q) (hh : AnalyticAt ℝ (C.g i) q) (v : Space) :
    push (C.vector i) v q = (grad (C.u i) v q,grad (C.f i) v q,grad (C.g i) v q) :=
  DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.prodMk
    (hg.differentiableAt.hasFDerivAt.prodMk hh.differentiableAt.hasFDerivAt)).fderiv v

namespace Spot
variable {S : Spot}

namespace Basic
variable (h : S.Basic)
include h

lemma projected :
    Tendsto (fun s => ((S.q s).1,(S.q s).2.1,(0:ℝ))) (tiny : Filter ℝ) (𝓝 0) :=
  (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)).tendsto _
    |>.comp h.tends

lemma trace_error (hf : AnalyticAt ℝ f 0) : S.eval f - S.atPlane (ground f) ≲ₐ S.z := by
  have he := analytic_diff hf h.tends h.projected (M := S.z)
    (mag_triple (by simp) (by simp) (by simpa using! same S.z))
  rwa [mag_real,along_sub,Dominated.abs_left] at he

lemma push_pay (C : Lens V) (i : Label m) (v : Space) :
    S.pay (push (C.vector i) v) = S.eval (grad (C.u i) v)*S.px +
      S.eval (grad (C.f i) v)*S.py + S.eval (grad (C.g i) v)*S.pz := by
  apply along_eq.mpr
  filter_upwards [h.tends.eventually (C.u_an i).eventually_analyticAt,
    h.tends.eventually (C.f_an i).eventually_analyticAt,
    h.tends.eventually (C.g_an i).eventually_analyticAt] with s ha hb hc
  simp only [Function.comp_apply,vector_deriv _ ha hb hc]

end Basic
end Spot
end FastSector

end STLC3
