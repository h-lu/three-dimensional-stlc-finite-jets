/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveWind
public import STLC3.Compressed
public import STLC3.TubeRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}


open PlaneWeight Tame.Preparation
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}

structure Focus (C : Lens V) (w : PlaneWeight) (t L : ℕ) where
  q : ℝ → Space
  analytic : AnalyticAt ℝ q 0
  height : Ground t (q 0)
  positive : 0 < L
  time : t ≤ L

namespace Focus
variable (P : Focus C w t L)

def lift (z : ℝ × Space) := (z.1,P.q z.1 + PlaneWeight.H t z.1 z.2)
def site (z : ℝ × Space) := w.zoom t L (P.lift z)
def φ := C.write ∘ P.site
def field (D : C.Model w t L i) := D.field ∘ P.lift

lemma lift_an : AnalyticAt ℝ P.lift 0 := by
  refine (analytic_fst _).prod ((P.analytic.comp_of_eq (analytic_fst _) rfl).fun_add ?_)
  exact analytic_eval ((H_an t _).comp (analytic_fst _)) (analytic_snd _)

lemma lift_eq (s : ℝ) : P.lift (s,0) = (s,P.q s) := by simp [lift]
lemma lift_zero : P.lift 0 = (0,P.q 0) := P.lift_eq 0

lemma site_an : AnalyticAt ℝ P.site 0 :=
  (w.zoom_an t L _).comp P.lift_an

lemma site_eq (s : ℝ) (v : Space) :
    P.site (s,v) = w.D t L s (P.q s) + w.D 0 L s v := by
  change w.D t L s (P.q s + PlaneWeight.H t s v) = _
  rw [map_add,w.D_comp P.time]

@[simp] lemma site_zero : P.site 0 = 0 := by
  rw [site,P.lift_zero,w.zoom_zero P.positive P.height]

lemma site_limit : Tendsto P.site (𝓝 0) (𝓝 0) := by
  simpa using P.site_an.continuousAt.tendsto

lemma φ_an : AnalyticAt ℝ P.φ 0 := C.write_an.comp_of_eq P.site_an P.site_zero
lemma φ_zero : P.φ 0 = 0 := by simp [φ]

lemma field_an (D : C.Model w t L i) : AnalyticAt ℝ (P.field D) 0 :=
  (D.analytic P.height).comp_of_eq P.lift_an P.lift_zero

lemma field_zero (D : C.Model w t L i) : P.field D 0 = D.limit (P.q 0) := by
  rw [field,Function.comp_apply,P.lift_zero]; rfl

lemma derivative (s : ℝ) (v : Space) :
    HasFDerivAt (fun u => P.site (s,u)) (w.D 0 L s) v := by
  simp only [P.site_eq]
  exact (w.D 0 L s).hasFDerivAt.const_add _

lemma spatial (s : ℝ) (v : Space) (ha : AnalyticAt ℝ C.write (P.site (s,v))) :
    HasFDerivAt (fun u => P.φ (s,u)) ((fderiv ℝ C.write (P.site (s,v))).comp (w.D 0 L s)) v :=
  ha.differentiableAt.hasFDerivAt.comp (f := fun u => P.site (s,u)) v (P.derivative s v)

end Focus
end FastSector

end STLC3
