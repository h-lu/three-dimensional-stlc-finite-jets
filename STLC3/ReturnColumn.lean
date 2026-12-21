/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}


section
variable (f : Family B D F i X univ K) (j : Fin n)

def finalD (s : ℝ) := fderiv ℝ (f.suffix s (j.val+1)) ((after f j).q s)

lemma finalD_limit : Tendsto (f.finalD j) (tiny : Filter ℝ) (𝓝 1) := by
  let u s := (last (j.val+1) (f.dur s),(after f j).q s)
  have ht : Tendsto u (tiny : Filter ℝ) (𝓝 0) :=
    (f.suffix_limit (j.val+1)).comp (tiny_limit.prodMk_nhds (Record.after_limit f j))
  let R := (ContinuousLinearMap.compL ℝ State (Times n × State) State).flip
    (ContinuousLinearMap.inr ℝ _ _)
  have he : R (fderiv ℝ (flow i X) 0) = 1 := by
    have hh : HasFDerivAt (fun x : State => flow i X (0,x)) (1 : State →L[ℝ] State) 0 :=
      (hasFDerivAt_id _).congr_of_eventuallyEq (flow_id i X)
    ext v : 1
    change fderiv ℝ (flow i X) (0,0) (0,v) = v
    rw [← SecondOrder.slice_eq (show AnalyticAt ℝ (flow i X) (0,0) from flow_analytic i X),
      hh.fderiv]
    rfl
  rw [← he]
  refine ((R.continuous.tendsto _).comp
    ((flow_analytic i X).fderiv.continuousAt.tendsto.comp ht)).congr' ?_
  filter_upwards [ht.eventually (flow_analytic i X).eventually_analyticAt] with s hs
  ext v : 1
  exact (SecondOrder.slice_eq hs v).symm

lemma finalD_unit : ∀ᶠ s in tiny, IsUnit (f.finalD j s) :=
  (f.finalD_limit j).eventually (IsOpen.mem_nhds Units.isOpen isUnit_one)

def localize (C : Lens V) (s : ℝ) :=
  (fderiv ℝ C.read ((after f j).q s)).comp (Ring.inverse (f.finalD j s))

lemma localize_apply (C : Lens V) :
    ∀ᶠ s in tiny, ∀ v, f.localize j C s (f.finalD j s v) =
      fderiv ℝ C.read ((after f j).q s) v := by
  filter_upwards [f.finalD_unit j] with s hs v
  rw [localize,ContinuousLinearMap.comp_apply,← mul_apply_eq_comp,
    Ring.inverse_mul_cancel _ hs,one_apply_eq_self]

lemma localize_limit (C : Lens V) :
    Tendsto (fun s => f.localize j C s F.ez) (tiny : Filter ℝ) (𝓝 eZ) := by
  have hi : Tendsto (fun s => Ring.inverse (f.finalD j s)) (tiny : Filter ℝ) (𝓝 1) := by
    have ht := (analyticAt_inverse (𝕜 := ℝ) (1 : (State →L[ℝ] State)ˣ)).continuousAt.tendsto
    simp only [Units.val_one,Ring.inverse_one] at ht
    exact ht.comp (f.finalD_limit j)
  have hh := ScaledPair.limit_eval (C.read_an.fderiv.continuousAt.tendsto.comp
    (Record.after_limit f j)) (ScaledPair.limit_eval hi (tendsto_const_nhds (x := F.ez)))
  have he : fderiv ℝ C.read 0 F.ez = eZ := by
    have hr : HasFDerivAt C.read (fderiv ℝ C.read 0) (C.write 0) := by
      rw [C.write_zero]; exact C.read_an.differentiableAt.hasFDerivAt
    have ht := hr.comp 0 C.write_an.differentiableAt.hasFDerivAt
    have hs := ht.unique ((hasFDerivAt_id _).congr_of_eventuallyEq C.return_space)
    rw [← C.normal_zero,Lens.normal,C.read_zero]
    exact DFunLike.congr_fun hs eZ
  simpa only [one_apply_eq_self,he] using! hh
end
end Hierarchy.Family

end STLC3
