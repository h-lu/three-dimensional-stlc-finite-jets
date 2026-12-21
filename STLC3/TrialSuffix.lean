/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialClosing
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

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

def exitMap (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (p : ℝ × Space) :=
  f.suffix p.1 j.val (C.write p.2)

lemma exitMap_an (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :
    AnalyticAt ℝ (f.exitMap C j) 0 := by
  have he := (Times.last_analytic j.val _).comp (f.dur_analytic.comp_of_eq
    (analytic_fst (0:ℝ × Space)) rfl)
  exact (flow_analytic i X).comp_of_eq
    (he.prod (C.write_an.comp_of_eq (analytic_snd _) rfl)) (by simp only [Function.comp_apply,Prod.fst_zero,Prod.snd_zero,f.dur_zero,last_zero,C.write_zero]; rfl)

lemma exitMap_eq (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :
    ∀ᶠ s in tiny, f.exitMap C j (s,(f.spot C j 0).q s) = f.stop s := by
  filter_upwards [Record.original f C j 0,tiny_limit.eventually (f.entry_stop j)] with s h₀ hs
  rw [exitMap,h₀,Record.entry_state]
  exact hs

lemma exitMap_derivative (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (v : Space) :
    fderiv ℝ (f.exitMap C j) 0 (0,v) = fderiv ℝ C.write 0 v := by
  have h : (fun v => f.exitMap C j (0,v)) =ᶠ[𝓝 0] C.write := by
    filter_upwards [C.write_limit.eventually (flow_id i X)] with p hp
    simp only [exitMap,suffix,f.dur_zero,last_zero,hp]
  exact (SecondOrder.slice_eq (a := (0:ℝ)) (v := (0:Space))
    (f.exitMap_an C j) v).symm.trans (DFunLike.congr_fun h.fderiv_eq v)

lemma lens_cancel (C : Lens V) (v : Space) :
    fderiv ℝ C.read 0 (fderiv ℝ C.write 0 v) = v := by
  have he : C.read ∘ C.write =ᶠ[𝓝 0] id := C.return_space
  have hr : HasFDerivAt C.read (fderiv ℝ C.read 0) (C.write 0) := by
    rw [C.write_zero]
    exact C.read_an.differentiableAt.hasFDerivAt
  have h := hr.comp 0 C.write_an.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)) v

lemma lens_vertical (C : Lens V) (d : ℝ) :
    fderiv ℝ C.write 0 (0,0,d) = d • F.ez := by
  have hh := C.normal_zero
  rw [Lens.normal,C.read_zero] at hh
  rw [show ((0,0,d):Space) = d • ((0,0,1):Space) by ext <;> simp,map_smul,hh]

end Hierarchy.Family

end STLC3
