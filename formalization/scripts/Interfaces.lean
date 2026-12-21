/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import STLC3.Statement
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
A local compatibility test for the pinned Mathlib, outside the proof library.
Compare the time hypotheses with the vector-valued a.e. interface below.
-/
open STLC3 MeasureTheory Set

#check IsPicardLindelof.continuousOn
#check IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
#check ODE_solution_unique_of_mem_Icc_right
#check HasFPowerSeriesAt.isBigO_sub_partialSum_pow
#check ContDiffAt.exists_lipschitzOnWith
#check ContractingWith.fixedPoint_isFixedPt

example {f : ℝ → State} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b → ∀ s ∈ uIcc a b,
      HasDerivAt (fun x => ∫ r in s..x, f r) (f t) t :=
  h.ae_hasDerivAt_integral

example {f : ℝ → State} {a b : ℝ} (h : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt f 0 t) :
    ∃ C, ∀ t ∈ uIcc a b, f t = C :=
  h.const_of_ae_hasDerivAt_zero hd

example {m : ℕ} {X : System m} {a : State} {τ : ℝ} {u : Control m} {q : ℝ → State}
    (h : X.Solves u a τ q) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t => q t i) 0 τ :=
  (EuclideanSpace.proj i : State →L[ℝ] ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval h.ac
