/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowScaledArc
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

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}

local notation "Ψ" => world (w := w) (L := L) (C := C)
local notation "δ₀" => V.δ w i

variable {A} {B : BoxTime → Space} {Φ : ℝ → Space → Space}

def Lifts (C : Lens V) (w : PlaneWeight) (L : ℕ) (i : Label m)
    (a : ℝ) (p : Space) (B : BoxTime → Space) :=
  ∀ᶠ z in 𝓝 (((0:ℝ),p),a), world (w := w) (L := L) (C := C) (z.1.1,B z) =
    X.evolve (corner_cube i) (z.1.1^(V.δ w i)*z.2) (world (w := w) (L := L) (C := C) z.1)

namespace Solution
variable (h : A.Solution p B)
include h

lemma exact : Lifts C w L i 0 p B := by
  have hL := w.ypos.trans_le A.basic
  let y := fun z : BoxTime => Ψ (z.1.1,B z)
  let t := fun z : BoxTime => -(z.1.1^δ₀*z.2)
  have ht : Tendsto t (𝓝 ((0,p),0)) (𝓝 0) := by
    have hu : Continuous t := by unfold t; fun_prop
    simpa only [t,mul_zero,neg_zero] using hu.tendsto ((0,p),0)
  have hy : Tendsto y (𝓝 ((0,p),0)) (𝓝 0) := (world_small hL p).comp h.lifted
  have hp := ht.prodMk_nhds hy
  let D := fun z => X.evolve (corner_cube i) (t z) (y z)
  have hd : ∀ᶠ z in 𝓝 (((0:ℝ),p),(0:ℝ)), D z = D (z.1,0) := by
    apply LocalODE.zero_speed
    filter_upwards [hp.eventually (X.evolve_cancel_deriv (corner_cube i)),h.original] with z h₁ h₂
    exact h₁ (fun r => y (z.1,r)) z.2 (z.1.1^δ₀) rfl rfl h₂
  have hz : Tendsto (@Prod.fst (ℝ × Space) ℝ) (𝓝 ((0,p),0)) (𝓝 (0,p)) :=
    continuousAt_fst.tendsto
  unfold Lifts
  filter_upwards [hd,hp.eventually (X.evolve_inverse (corner_cube i)),hz.eventually h.initial,
    ((world_small hL p).comp hz).eventually X.evolve_zero_time] with z he hi h₀ hr
  have hr' : X.evolve (corner_cube i) (t z) (y z) = Ψ z.1 := by
    refine he.trans ?_
    simp only [D,t,y,mul_zero,neg_zero,h₀,Prod.mk.eta]
    exact hr _
  change X.evolve (corner_cube i) (-(t z)) (X.evolve (corner_cube i) (t z) (y z)) = y z at hi
  rw [hr',show -(t z) = _ from neg_neg _] at hi
  exact hi.symm

end Solution

structure Explicit (A : C.Model w 0 L i) (Φ : ℝ → Space → Space) : Prop where
  smooth : Continuous (Function.uncurry Φ)
  start : ∀ p, Φ 0 p = p
  add : ∀ a b p, Φ b (Φ a p) = Φ (a+b) p
  cancel : ∀ (r : ℝ → Space) t, HasDerivAt r (A.limit (r t)) t →
    HasDerivAt (fun u => Φ (-u) (r u)) 0 t

lemma Solution.face (h : A.Solution p B) (e : A.Explicit Φ) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), B ((0,z.1),z.2) = Φ z.2 z.1 := by
  have ht : Tendsto (fun z : Space × ℝ => (((0:ℝ),z.1),z.2)) (𝓝 (p,0)) (𝓝 ((0,p),0)) := by
    exact (tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  let D := fun z : Space × ℝ => Φ (-z.2) (B ((0,z.1),z.2))
  have hd : ∀ᶠ z in 𝓝 (p,(0:ℝ)), D z = D (z.1,0) := by
    apply LocalODE.zero_speed
    filter_upwards [ht.eventually h.motion] with z hz
    exact e.cancel (fun t => B ((0,z.1),t)) _ hz
  filter_upwards [hd,(continuousAt_fst.tendsto.comp ht).eventually h.initial] with z he hi
  simp only [D,neg_zero,e.start,Function.comp_apply] at he hi
  have hh := congrArg (Φ z.2) (he.trans hi)
  rwa [e.add,neg_add_cancel,e.start] at hh

end Lens.Model
end FastSector

end STLC3
