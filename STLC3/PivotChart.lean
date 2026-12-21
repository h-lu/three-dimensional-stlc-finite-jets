/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightDrop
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

variable {e : FastLabel F X}

namespace View
def pivot (V : View H) (e : FastLabel F X) : View H := {V with ref := e}
end View

namespace Lens
variable (C : Lens V) (e : FastLabel F X)

def pivot : Lens (V.pivot e) := ⟨C.flip,C.carrier⟩
def change := (C.pivot e).read ∘ C.write
def cx (q : Space) := (C.change e q).1
def cy (q : Space) := (C.change e q).2.1
def cz (q : Space) := (C.change e q).2.2

lemma change_an : AnalyticAt ℝ (C.change e) 0 :=
  (C.pivot e).read_an.comp_of_eq C.write_an C.write_zero

@[simp] lemma change_zero : C.change e 0 = 0 := by simp [change]
@[simp] lemma cx_zero : C.cx e 0 = 0 := by simp [cx]
@[simp] lemma cy_zero : C.cy e 0 = 0 := by simp [cy]
@[simp] lemma cz_zero : C.cz e 0 = 0 := by simp [cz]

lemma cx_an : AnalyticAt ℝ (C.cx e) 0 := (analytic_fst _).comp (C.change_an e)
lemma cy_an : AnalyticAt ℝ (C.cy e) 0 :=
  (analytic_fst _).comp ((analytic_snd _).comp (C.change_an e))
lemma cz_an : AnalyticAt ℝ (C.cz e) 0 :=
  (analytic_snd _).comp ((analytic_snd _).comp (C.change_an e))

lemma change_relates (i : Label m) :
    Relates (C.change e) 0 (C.vector i) ((C.pivot e).vector i) :=
  (C.relates_write i).comp (by rw [C.write_zero]; exact (C.pivot e).relates_read i)

lemma matrix_change : ∀ᶠ q in 𝓝 (0:Space), ∀ v,
    fderiv ℝ (C.change e) q v =
      (grad (C.cx e) v q,grad (C.cy e) v q,grad (C.cz e) v q) := by
  filter_upwards [(C.cx_an e).eventually_analyticAt,(C.cy_an e).eventually_analyticAt,
    (C.cz_an e).eventually_analyticAt] with q hx hy hz v
  exact DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.prodMk
    (hy.differentiableAt.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt)).fderiv v

lemma read_write (v : Space) : fderiv ℝ C.read 0 (fderiv ℝ C.write 0 v) = v := by
  have ha := C.read_an.differentiableAt.hasFDerivAt
  have hc : HasFDerivAt C.read (fderiv ℝ C.read 0) (C.write 0) := C.write_zero.symm ▸ ha
  exact DFunLike.congr_fun ((hc.comp _ C.write_an.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq C.return_space)) v

lemma change_derivative (v : Space) :
    fderiv ℝ (C.change e) 0 v = fderiv ℝ (C.pivot e).read 0 (fderiv ℝ C.write 0 v) := by
  have ha : DifferentiableAt ℝ (C.pivot e).read (C.write 0) := by
    rw [C.write_zero]
    exact (C.pivot e).read_an.differentiableAt
  rw [change,fderiv_comp _ ha C.write_an.differentiableAt,C.write_zero]
  rfl

lemma change_vertical :
    grad (C.cx e) eZ 0 = 0 ∧ grad (C.cy e) eZ 0 = 0 ∧ grad (C.cz e) eZ 0 = 1 := by
  have he (D : Lens V) : fderiv ℝ D.write 0 eZ = F.ez := by
    simpa only [normal,D.read_zero] using! D.normal_zero
  have hh := (C.pivot e).read_write eZ
  have hp := (C.pivot e).normal_zero
  rw [normal,(C.pivot e).read_zero] at hp
  change fderiv ℝ (C.pivot e).write 0 eZ = _ at hp
  rw [hp,← he C,← C.change_derivative e,
    (C.matrix_change e).self_of_nhds] at hh
  exact ⟨congrArg Prod.fst hh,congrArg (fun q : Space => q.2.1) hh,
    congrArg (fun q : Space => q.2.2) hh⟩

end Lens
end FastSector

end STLC3
