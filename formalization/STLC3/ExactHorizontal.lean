/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PullColumn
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

def colX := f.pullX C j y + f.slotCharge y * f.vertX C j
def colY := f.pullY C j y + f.slotCharge y * f.vertY C j
def rayX := (f.spot C j 1).dx + f.bill j * f.vertX C j
def rayY := (f.spot C j 1).dy + f.bill j * f.vertY C j
end

theorem Realizes.eliminate (h : f.Realizes P Q b c) (hj : f.Live j) (hy : f.Live y)
    (hx : σ*f.rayX C j + x*f.colX C j j + z*f.colX C j y = 0)
    (hz : σ*f.rayY C j + x*f.colY C j j + z*f.colY C j y = 0) :
    f.Tests j y σ x z := by
  simp only [colX,colY,rayX,rayY,Record.dx,Record.dy] at hx hz
  rw [← along_repr σ,← along_repr x,← along_repr z] at hx hz
  filter_upwards [along_eq.mp hx,along_eq.mp hz,f.vertical_criterion j C,
    (f.suffix_part j).filter_mono tiny_le,f.localize_apply j C,h.charges.filter_mono tiny_le]
    with s h₁ h₂ hv hp hu hh g
  let a := Scale.repr σ s
  let b := Scale.repr x s
  let d := Scale.repr z s
  let A := f.extended s g
  let v := A.variation j y a b d
  let t := a*f.billAt s j+b*f.toll s j+d*f.toll s y
  have he : f.covector s (A.D v) = -t := by
    change ((f.covector s).comp A.D) v = _
    have hc := (hh g).1
    simp only [v,A,Data.variation,map_add,map_smul,hc.part,hc.active j hj,hc.active y hy,
      t,billAt,smul_eq_mul]
    change a * -f.billAt s j + b * -f.toll s j + d * -f.toll s y = _
    unfold billAt
    ring
  have ha : f.localize j C s (A.D v) =
      a • fderiv ℝ C.read ((after f j).q s) (radial (after f j).q s) +
      b • f.pulled C j j s + d • f.pulled C j y s := by
    simp only [v,A,Data.variation,map_add,map_smul,hp g,f.terminal_eq]
    rw [← hu]
    rfl
  apply hv _ t he <;> rw [ha] <;>
    simp only [t,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · convert h₁ using 1
    dsimp only [a,b,d]; ring
  convert h₂ using 1
  dsimp only [a,b,d]; ring
end Hierarchy.Family

end STLC3
