/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}

namespace ArcRate
variable (h : ArcRate f p)
include h


lemma sub_line {l : ℝ → ℝ} (hl : AnalyticAt ℝ l 0) :
    ArcRate (fun z => f z - z.2*l z.1) (fun w => p w - along tiny l) := by
  refine ⟨fun w hw => (h.an w hw).fun_sub ((analytic_snd _).fun_mul
    (hl.comp_of_eq (analytic_fst _) rfl)),?_⟩
  intro w hw
  rw [← h.rate w hw,arc,arc,← along_sub,along_eq]
  have ht : Tendsto (fun s => (s,w)) (tiny : Filter ℝ) (𝓝 (0,w)) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (h.an _ hw).eventually_analyticAt,
    tiny_limit.eventually hl.eventually_analyticAt] with s hs ha
  have hh := hs.fun_sub ((analytic_snd _).fun_mul (ha.comp_of_eq (analytic_fst _) rfl))
  exact (fraction_deriv hh).unique (by simpa only [one_mul] using!
    ((fraction_deriv hs).sub ((hasDerivAt_id' w).mul_const (l s))))

lemma affine (hd : ∀ w ∈ Icc (0:ℝ) 1, p w - N ≪ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc f u - arc f v - scalar tiny (u-v)*N ≪ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  let l (s : ℝ) := fractionDr f (s,0)
  have hl : AnalyticAt ℝ l 0 := strip_slice (analytic_eval (h.an 0 h₀).fderiv analyticAt_const)
  have he : along tiny l = p 0 := h.rate _ h₀
  have hs := (h.sub_line hl).small (M := M) (fun w hw => by
    rw [he]; exact (hd w hw).step (hd _ h₀).reverse) hu hv
  have eq (w : ℝ) : arc (fun z => f z - z.2*l z.1) w = arc f w - scalar tiny w*p 0 :=
    by rw [← he]; rfl
  rw [eq,eq,sub_sub_sub_comm,← sub_mul,show scalar tiny u - scalar tiny v = scalar tiny (u-v) from rfl] at hs
  apply hs.step
  rw [← mul_sub]
  exact Faint.unit_mul (scalar_size _ _) (hd 0 h₀)

lemma advance (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N) : arc f 1 - arc f 0 ∼ₐ N := by
  simpa only [Equivalent,sub_zero,show scalar tiny 1 = 1 from rfl,one_mul] using h.affine
    (fun _ hw => (hd _ hw).error) (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)

end ArcRate
end Taylor

end STLC3
