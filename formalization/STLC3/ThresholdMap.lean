/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FixedRatio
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

lemma func_max {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Func f) (hg : Func g) : Func (fun x => max (f x) (g x)) := by
  simp only [max_def]
  exact Func.ite (hf.le hg) hg hf

lemma func_min {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Func f) (hg : Func g) : Func (fun x => min (f x) (g x)) := by
  simp only [min_def]
  exact Func.ite (hf.le hg) hf hg

def clamp (r z : ℝ) := max (min z r) (-r)

lemma clamp_le (hr : 0 ≤ r) (z : ℝ) : |clamp r z| ≤ r :=
  abs_le.mpr ⟨le_max_right ..,max_le (min_le_right ..) (by linarith)⟩

lemma clamp_eq (h : |z| ≤ r) : clamp r z = z := by
  rw [clamp,min_eq_left (abs_le.mp h).2,max_eq_left (abs_le.mp h).1]

lemma clamp_sub (r z w : ℝ) : |clamp r z - clamp r w| ≤ |z-w| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,id,clamp] using
    ((LipschitzWith.id.min_const r).max_const (-r)).dist_le_mul z w

abbrev RayArgs := ((ℝ × ℝ) × ℝ) × ℝ

def slopeMap (A : Study) (r ε q d z v : ℝ) :=
  - A.residue (ε*d) ((1-d)*q) q (clamp r (z-d*v)) (clamp r z) / d

def threshold (A : Study) (r : ℝ) (x : RayArgs) :=
  sSup {v | A.slopeMap r x.1.1.1 x.1.2 x.1.1.2 x.2 v = v}

lemma Valid.threshold_func (h : A.Valid X) (r : ℝ) : Func (A.threshold r) := by
  have m := Func.fst (E := RayArgs) (F := ℝ)
  have a := Func.fst.comp m
  have ε := Func.fst.comp (Func.fst.comp a)
  have d := Func.snd.comp (Func.fst.comp a)
  have q := Func.snd.comp a
  have z := Func.snd.comp m
  have v := Func.snd (E := RayArgs) (F := ℝ)
  have hc : Func (clamp r) := func_max (func_min Func.id (Func.const r)) (Func.const (-r))
  have u := hc.comp (z.sub (d.mul v))
  have w := hc.comp z
  have hv := h.func.comp ((ε.mul d).prod ((((Func.const 1).sub d).mul q).prod q |>.prod (u.prod w)))
  exact (((hv.sub (w.sub u)).neg.div d).eq v).sup

/-- Parameters for the scalar contraction in the height argument. -/
structure MarginRange (A : Study) (X : System m) (R C b r ε q d : ℝ) : Prop extends
    A.Range X R C b r where
  small : ε ∈ Ioc 0 r
  slope : A.slopeCost C * ε ≤ 1/16
  outer : q ∈ Ioc 0 r
  drop : d ∈ Ioc 0 1

end Study
end System
end STLC3
