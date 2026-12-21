/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalCriterion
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

open Hinge
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ}
variable {σ x z d₁ d₂ : Value tiny}


section
variable (f : Family B D F i X univ K) (C : Lens V) (j y : Fin n)

def pulled (s : ℝ) := f.localize j C s (f.terminal s y (f.stop s))
def pullX := along tiny fun s => (f.pulled C j y s).1
def pullY := along tiny fun s => (f.pulled C j y s).2.1

def vertX := along tiny fun s => (f.localize j C s F.ez).1
def vertY := along tiny fun s => (f.localize j C s F.ez).2.1

lemma vertX_small : f.vertX C j ≪ₐ 1 :=
  infinitesimal.mpr (continuous_fst.tendsto _ |>.comp (f.localize_limit j C))

lemma vertY_small : f.vertY C j ≪ₐ 1 :=
  infinitesimal.mpr ((continuous_fst.comp continuous_snd).tendsto _ |>.comp
    (f.localize_limit j C))

lemma pull_exact (h : ∀ᶠ s in tiny, Relates (f.suffix s (j.val+1)) ((after f j).q s)
      (X.vertex (i y)) (f.terminal s y)) :
    f.pullX C j y = (f.spot C j 1).vx (C.vector (i y)) ∧
    f.pullY C j y = (f.spot C j 1).vy (C.vector (i y)) := by
  have he : ∀ᶠ s in tiny, f.pulled C j y s =
      fderiv ℝ C.read ((after f j).q s) (X.vertex (i y) ((after f j).q s)) := by
    filter_upwards [h,f.localize_apply j C,(f.suffix_end j).filter_mono tiny_le]
      with s hs hu hv
    rw [pulled,← hv,← hs.atPoint]
    exact hu _
  rw [Record.vx,Record.vy]
  exact ⟨along_eq.mpr (he.mono fun _ h => congrArg Prod.fst h),
    along_eq.mpr (he.mono fun _ h => congrArg (fun z : Space => z.2.1) h)⟩

lemma pull_first :
    f.pullX C j j = (f.spot C j 1).vx (C.vector (i j)) ∧
    f.pullY C j j = (f.spot C j 1).vy (C.vector (i j)) :=
  f.pull_exact C j j ((tiny_limit.prodMk_nhds (Record.after_limit f j)).eventually
    (f.suffix_relates j))
end
end Hierarchy.Family

end STLC3
