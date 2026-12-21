/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

structure DualBox (X : System m) (i j : Label m) (F : Frame) where
  Y : Coordinates
  L : State ≃L[ℝ] Space
  I : Space → State
  inv : Inverse Y I L
  axis : L (X.vertex i 0) = (0,1,0)
  time : L (X.vertex j 0) = (1,0,0)
  up : L (F.point 0 1) = (0,0,1)
  height : ∀ q, (L q).2.2 = F.Z q
  hold_t : Integral X i Y.T
  hold_z : Integral X i Y.Z
  hold_a : Integral X j Y.A

lemma Coordinates.differential (h : HasFDerivAt Y.read L.toContinuousLinearMap 0) (p : State) :
    L p = (fderiv ℝ Y.T 0 p,fderiv ℝ Y.A 0 p,fderiv ℝ Y.Z 0 p) :=
  congrArg (fun f : State →L[ℝ] Space => f p)
    (h.unique (Y.time.differentiableAt.hasFDerivAt.prodMk
      (Y.axis.differentiableAt.hasFDerivAt.prodMk Y.height.differentiableAt.hasFDerivAt)))

namespace DualBox
variable (B : DualBox X i j F)

lemma axis_rate : rate X i B.Y.A 0 = 1 :=
  congrArg (fun p : Space => p.2.1)
    ((Coordinates.differential B.inv.forward _).symm.trans B.axis)

lemma time_rate : rate X j B.Y.T 0 = 1 :=
  congrArg Prod.fst ((Coordinates.differential B.inv.forward _).symm.trans B.time)

lemma height_rate : rate X j B.Y.Z 0 = 0 :=
  congrArg (fun p : Space => p.2.2)
    ((Coordinates.differential B.inv.forward _).symm.trans B.time)

def slope (p : Space) := rate X j B.Y.Z (B.I p) / rate X j B.Y.T (B.I p)

lemma analytic_slope : AnalyticAt ℝ B.slope 0 :=
  ((rate_analytic X j B.Y.height).comp_of_eq B.inv.regular B.inv.zero).fun_div
    ((rate_analytic X j B.Y.time).comp_of_eq B.inv.regular B.inv.zero)
    (by rw [B.inv.zero,B.time_rate]; exact one_ne_zero)

lemma slope_zero : B.slope 0 = 0 := by rw [slope,B.inv.zero,B.height_rate,zero_div]

def normalized (w : Space) := B.slope (w.1,w.2.1*w.1,w.2.2*w.1)

lemma scaled (C : ℝ) : Scaled B.normalized C 0 := by
  constructor
  · intro y _
    have h := analytic_fst ((0:ℝ),y)
    exact B.analytic_slope.comp_of_eq
      (h.prod ((((analytic_fst y).comp (analytic_snd _)).fun_mul h).prod
        (((analytic_snd y).comp (analytic_snd _)).fun_mul h))) (by simp)
  intro y _
  exact Eventually.of_forall fun p => by
    simp only [normalized,mul_zero]
    exact B.slope_zero

lemma strip (hc : 1 < C) : ∃ k,
    Position.Strip k (fun _ => 0) (fun t => 2*t) C 1 ∧
    OnStrip C (fun w => Position.row k w.1 (w.2.2/w.1) w.2.1 = B.slope w) := by
  obtain ⟨k,hk,he⟩ := (B.scaled C).strip (by simp) hc Func.id
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨k,hk,?_⟩
  unfold OnStrip
  filter_upwards [he,self_mem_nhdsWithin] with t h ht a ha z hz
  simpa only [normalized,id_eq,div_mul_cancel₀ _ (ne_of_gt ht)] using h _ ha _ hz

end DualBox
end MonotoneChart
end STLC3
