/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceMiddle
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

open PolynomialFlow Lens.Model
variable {w : PlaneWeight} {L : ℕ} {J : Individual C i}
    {A : C.Model w 0 L i} {B : BoxTime → Space} {P₀ : FastSector.Pattern C}
    {q : ℝ → Space} {γ : ℝ → ℝ} {u₀ t : ℝ}


lemma Lens.radial_flow (hn : C.ε < 0) :
    ∀ᶠ p in 𝓝 (0:Space × ℝ), X.evolve (corner_cube V.ref.val) p.2 (C.write p.1) =
      C.write (p.1.1-p.2,p.1.2) := by
  let D := fun p : Space × ℝ => (p.1.1-p.2,p.1.2)
  let y := C.write ∘ D
  let t := fun p : Space × ℝ => -(1*p.2)
  let i := V.ref.val
  have hε : C.ε = -1 := by
    have he : |C.ε| = 1 := Fan.sign_abs _
    rw [abs_of_neg hn] at he
    linarith
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by
    simpa [t] using! (show Continuous t by unfold t; fun_prop).tendsto 0
  have hh : Tendsto D (𝓝 0) (𝓝 0) := by
    simpa [D] using! (show Continuous D by unfold D; fun_prop).tendsto 0
  have hp := ht.prodMk_nhds (C.write_limit.comp hh)
  let R := fun p => X.evolve (corner_cube i) (t p) (y p)
  have hd : ∀ᶠ p in 𝓝 (0:Space × ℝ), R p = R (p.1,0) := by
    apply LocalODE.zero_speed
    filter_upwards [hp.eventually (X.evolve_cancel_deriv (corner_cube i)),
      hh.eventually C.ref_vector,hh.eventually (C.relates_write i).eq,
      hh.eventually C.write_an.eventually_analyticAt] with p hc hv he ha
    have hu : HasDerivAt (fun r => D (p.1,r)) (C.vector i (D p)) p.2 := by
      rw [show C.vector i (D p) = _ from hv,hε]
      exact ((hasDerivAt_id' p.2).const_sub p.1.1).prodMk (hasDerivAt_const _ p.1.2)
    have hw := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hu
    rw [he] at hw
    apply hc (fun r => y (p.1,r)) p.2 1 rfl rfl
    rw [one_smul]
    exact hw
  filter_upwards [hd,hp.eventually (X.evolve_inverse (corner_cube i)),
    (C.write_limit.comp continuousAt_fst.tendsto).eventually X.evolve_zero_time]
    with p he hi hz
  have hw : X.evolve (corner_cube i) (t p) (y p) = C.write p.1 := by
    refine he.trans ?_
    simp only [R,t,mul_zero,neg_zero,y,Function.comp_apply,D,sub_zero,Prod.mk.eta]
    exact hz _
  change X.evolve (corner_cube i) (-(t p)) (X.evolve (corner_cube i) (t p) (y p)) = y p at hi
  rw [hw,show -(t p) = p.2 by simp [t]] at hi
  exact hi

end FastSector

end STLC3
