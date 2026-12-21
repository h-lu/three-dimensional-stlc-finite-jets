/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileJoin
public import STLC3.WindowRegion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

namespace Duo
variable {D : Duo X}

variable {h ζ θ δ : ℝ} {W : Row} {p q : Pair} {J : Space → State}
    {Y : ℝ → ℝ}


def point (W : Row) (p : Pair) : Space := (p.1,W.space p)
def column (W : Row) (p : Pair) : Space :=
  (W.f p.1 (W.space p),W.g p.1 (W.space p),W.a p.1 (W.space p))

def clockCol : Space := (1,0,0)
def heightCol : Space := (0,1,0)
def moveCol : Space := (0,0,1)

/-- Comparison at the point of the reference surface with coordinates
p. The transverse time and height columns have the same scale h.
The horizontal column can have a completely different scale σ. -/
structure ChartAt (D : Duo X) (J : Space → State) (W : Row) (e : State)
    (B σ h ζ : ℝ) (p : Pair) : Prop where
  regular : DifferentiableAt ℝ J (point W p)
  first : fderiv ℝ J (point W p) moveCol = σ • X.velocity D.u (J (point W p))
  second : fderiv ℝ J (point W p) (column W p) = X.velocity D.v (J (point W p))
  time : ‖fderiv ℝ J (point W p) clockCol‖ ≤ B*h
  up : ‖fderiv ℝ J (point W p) heightCol-h • e‖ ≤ ζ*h
  capacity : σ ≤ B*D.capacity (J (point W p))

def curve (J : Space → State) (W : Row) (a Y : ℝ → ℝ) (t : ℝ) :=
  J (point W (a t,Y t))

lemma velocity (hc : ChartAt D J W e B σ h ζ (a s,Y s))
    (he : ReferenceAt W η c b θ a Y s) :
    HasDerivAt (curve J W a Y)
      (b • X.velocity D.v (curve J W a Y s) + (c*σ) • X.velocity D.u (curve J W a Y s)
       + θ • fderiv ℝ J (point W (a s,Y s)) heightCol
       + (deriv a s-W.f (a s) (W.H (a s),Y s)*b) •
         fderiv ℝ J (point W (a s,Y s)) clockCol) s := by
  have hh := he.time.hasDerivAt.prodMk (he.vertical.prodMk he.horizontal)
  have hd := hc.regular.hasFDerivAt.comp_hasDerivAt s hh
  have hi : ((deriv a s,W.g (a s) (W.H (a s),Y s)*b+θ,W.a (a s) (W.H (a s),Y s)*b+c) : Space)
      = b • column W (a s,Y s) + c • moveCol + θ • heightCol +
        (deriv a s-W.f (a s) (W.H (a s),Y s)*b) • clockCol := by
    ext <;> simp [column,moveCol,heightCol,clockCol,Row.space] <;> ring
  rw [hi,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hc.first,hc.second,
    smul_smul] at hd
  exact hd

lemma error (hc : ChartAt D J W e B σ h ζ (a s,Y s))
    (he : ReferenceAt W η c b θ a Y s) (hk : 0 ≤ θ) :
    ‖deriv (curve J W a Y) s-
      (b • X.velocity D.v (curve J W a Y s)+(c*σ) • X.velocity D.u (curve J W a Y s))-
      (h*θ) • e‖ ≤ (ζ+η*B)*(h*θ) := by
  rw [(velocity hc he).deriv,add_assoc,add_sub_cancel_left,add_sub_right_comm,
    mul_comm h θ,← smul_smul,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hk,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left hc.up hk)
    (mul_le_mul he.residual hc.time (norm_nonneg _) ((abs_nonneg _).trans he.residual))).trans_eq
      (by ring)

end Duo
end Comparison
end STLC3
