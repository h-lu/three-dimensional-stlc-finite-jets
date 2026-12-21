/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EulerHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}



lemma ArcRate.product (h : ArcRate f p) (k : ArcRate g q) :
    ArcRate (fun z => f z * g z) (fun r => p r * arc g r + arc f r * q r) := by
  refine ⟨fun _ hu => (h.an _ hu).fun_mul (k.an _ hu),?_⟩
  intro u hu
  rw [← h.rate u hu,← k.rate u hu]
  apply along_eq.mpr
  filter_upwards [(Sheet.fixed_limit u).eventually (h.an _ hu).eventually_analyticAt,
    (Sheet.fixed_limit u).eventually (k.an _ hu).eventually_analyticAt] with s hf hg
  exact (fraction_deriv (hf.fun_mul hg)).unique ((fraction_deriv hf).mul (fraction_deriv hg))

lemma ArcRate.rename (h : ArcRate f p) (he : ∀ r, p r = q r) : ArcRate f q :=
  funext he ▸ h

end Taylor

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


def eX : Space := (1,0,0)
def eY : Space := (0,1,0)
def eZ : Space := (0,0,1)
def push (Y : Space → Space) (v : Space) (q : Space) := fderiv ℝ Y q v
def grad (f : Space → ℝ) (v : Space) (q : Space) := fderiv ℝ f q v

def Leg.test (D : Leg) (v : Space) (z : Domain) := D.sheet.p z (Box.axes D.frame v)

lemma Leg.test_x (D : Leg) : D.test eX = D.px := by
  funext z
  simp [test,eX,Box.axial,px,Sheet.P]
lemma Leg.test_y (D : Leg) : D.test eY = D.py := by
  have hh : Box.axes D.frame eY = D.frame.ey := by
    apply D.frame.by_coords <;> simp [eY,Box.first_axis,Box.second_axis,Box.third_axis]
  funext z
  rw [test,hh]; rfl
lemma Leg.test_z (D : Leg) : D.test eZ = D.pz := by
  funext z
  rw [test,eZ,Box.upright]; rfl

end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

namespace Record
variable (C : Lens V)

lemma adjoint (hj : f.Live j) (v : Space) :
    ArcRate ((f.leg C j).test v)
      (fun ρ => -((f.leg C j).time * (f.spot C j ρ).pay (push (C.vector (i j)) v))) := by
  refine ⟨fun _ _ => Sheet.eval_an (dual f C j _) _,?_⟩
  intro ρ hρ
  have ht : Tendsto (f.spot C j ρ).q (tiny : Filter ℝ) (𝓝 0) := by
    simp_rw [show (f.spot C j ρ).q = _ from funext (point C f j ρ)]
    exact C.read_limit.comp (limit f j ρ)
  apply along_eq.mpr
  filter_upwards [solves f C j hj hρ,ht.eventually (C.vector_an _).eventually_analyticAt] with s hs hv
  have he := hs.row hv v
  rw [Sheet.pay3 F ((f.record C j).p (s,ρ))] at he
  let L := ContinuousLinearMap.apply ℝ ℝ (Box.axes F v)
  have hh := L.hasFDerivAt.comp _ hs.dual.differentiableAt.hasFDerivAt
  change fractionDr (L ∘ (f.record C j).p) (s,ρ) = _
  rw [fractionDr,hh.fderiv,ContinuousLinearMap.comp_apply]
  exact he

end Record
end Hierarchy.Family

end STLC3
