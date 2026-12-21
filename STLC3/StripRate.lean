/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcCoefficients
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

variable {x y : ℝ → Value tiny}


/-- Analytic after clearing a common denominator independent of the segment fraction. -/
def StripRate (x p : ℝ → Value tiny) :=
  ∃ (a : ℝ → ℝ) (f : Domain → ℝ), AnalyticAt ℝ a 0 ∧ along tiny a ≠ 0 ∧
    ArcRate f (fun w => along tiny a*p w) ∧ ∀ w, arc f w = along tiny a*x w

namespace StripRate
lemma of_arc (h : ArcRate f p) : StripRate (arc f) p :=
  ⟨fun _ => 1,f,analyticAt_const,one_ne_zero,h.rename (fun _ => (one_mul _).symm),
    fun _ => (one_mul _).symm⟩

lemma sub (h : StripRate x p) (k : StripRate y q) :
    StripRate (fun w => x w-y w) (fun w => p w-q w) := by
  obtain ⟨a,f,ha,ha',hf,hx⟩ := h
  obtain ⟨b,g,hb,hb',hg,hy⟩ := k
  refine ⟨_,_,ha.fun_mul hb,mul_ne_zero ha' hb',
    ((hf.factor hb).sub (hg.factor ha)).rename ?_,?_⟩
  · intro w
    rw [along_mul]; ring
  intro w
  change along tiny b * arc f w - along tiny a * arc g w = _
  rw [hx,hy,along_mul]; ring

lemma factor (h : StripRate x p) (hm : RegularValue M) :
    StripRate (fun w => M*x w) (fun w => M*p w) := by
  obtain ⟨a,f,ha,ha',hf,hx⟩ := h
  obtain ⟨b,hb,rfl⟩ := hm
  refine ⟨_,_,ha,ha',(hf.factor hb).rename (fun w => mul_left_comm ..),?_⟩
  intro w
  change along tiny b * arc f w = _
  rw [hx,mul_left_comm]

lemma divide (h : StripRate x p) (hm : RegularValue M) (hn : M ≠ 0) :
    StripRate (fun w => x w/M) (fun w => p w/M) := by
  obtain ⟨a,f,ha,ha',hf,hx⟩ := h
  obtain ⟨b,hb,rfl⟩ := hm
  refine ⟨_,_,ha.fun_mul hb,mul_ne_zero ha' hn,hf.rename ?_,?_⟩
  · intro w
    rw [along_mul,mul_assoc,mul_div_cancel₀ _ hn]
  intro w
  rw [hx,along_mul,mul_assoc,mul_div_cancel₀ _ hn]

lemma small (h : StripRate x p) (hd : ∀ w ∈ Ioo (0:ℝ) 1, p w ≪ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    x u-x v ≪ₐ M := by
  obtain ⟨a,f,_,ha,hf,hx⟩ := h
  have hh := hf.inner_small (fun _ hw => (hd _ hw).mul_left _) hu hv
  rw [hx,hx,← mul_sub] at hh
  exact hh.remove_left ha

end StripRate
end Taylor

end STLC3
