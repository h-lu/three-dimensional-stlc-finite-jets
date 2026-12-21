/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TerminalColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma Faint.resume (h : x-y ≪ₐ z) (g : y ≪ₐ z) : x ≪ₐ z := by
  simpa only [sub_add_cancel] using h.add g

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}


def dc (S : Spot) (C : Lens V) := -C.sign * scalar tiny S.ordX
def lc (S : Spot) (C : Lens V) := C.sign * scalar tiny S.ordY

lemma Basic.dc_size (h : S.Basic) (C : Lens V) : S.dc C ≍ₐ 1 :=
  ⟨scalar_size tiny (-C.ε*S.ordX),scalar_lower (mul_ne_zero (neg_ne_zero.mpr C.ε_ne) h.xr.1.ne')⟩
lemma Basic.lc_size (h : S.Basic) (C : Lens V) : S.lc C ≍ₐ 1 :=
  ⟨scalar_size tiny (C.ε*S.ordY),scalar_lower (mul_ne_zero C.ε_ne h.yr.1.ne')⟩
end Spot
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

variable {y z : Fin n} {M d₁ d₂ : Value tiny} {P : FastSector.Pattern C}

theorem solve_turn (hs : (f.spot C j 1).Report P) (hv : P.Valid)
    (hp : f.bill j ≲ₐ (f.spot C j 1).y)
    (hi : (i y,true) ∈ P.roles) (hi' : (i z,false) ∈ P.roles)
    (hd : f.Column C j y (C.d₀ (i y) (f.spot C j 1)))
    (hl : f.Column C j z (C.l₀ (i z) (f.spot C j 1)))
    (hz : C.d₀ (i y) (f.spot C j 1)*(f.spot C j 1).z ≪ₐ (f.spot C j 1).y)
    (hz' : C.l₀ (i z) (f.spot C j 1)*(f.spot C j 1).z ≪ₐ (f.spot C j 1).y) :
    ∃ s t, s ∼ₐ (f.spot C j 1).dc C*C.d₀ (i y) (f.spot C j 1) ∧
      t ∼ₐ (f.spot C j 1).lc C*C.l₀ (i z) (f.spot C j 1) ∧
      f.rayX C j+s*f.colX C j y+t*f.colX C j z = 0 ∧
      f.rayY C j+s*f.colY C j y+t*f.colY C j z = 0 := by
  let S := f.spot C j 1
  have hx := (C.sign_unit S.x).2
  have hy : S.y ≲ₐ -C.sign*S.y := by rw [neg_mul,Dominated.neg_right]; exact (C.sign_unit _).2
  have ha := (hd.x.trans hx).step (hs.d_speed hv hi).error
  have hb := (hd.y'.resume (hs.d_drift hv hi hz)).trans hy
  have hc := (hl.x.resume (hs.l_drift hv hi')).trans hx
  have hδ := (hl.y'.trans hy).step (hs.l_speed hv hi' hz').error
  obtain ⟨hx',hy'⟩ := ray_equiv hs.toBasic hp
  have he : f.rayX C j ∼ₐ -(S.dc C) * (C.sign*S.x) := by
    rw [Spot.dc,neg_mul C.sign,neg_neg,mul_mul_mul_comm,C.sign_sq,one_mul]
    exact hx'
  have hf : f.rayY C j ∼ₐ -(S.lc C) * (-C.sign*S.y) := by
    rw [Spot.lc,neg_mul C.sign,neg_mul_neg,mul_mul_mul_comm,C.sign_sq,one_mul]
    exact hy'
  obtain ⟨s,t,hu,hv,hw,hr⟩ := cramer_approx ha hb hc hδ he hf
    ((C.sign_unit _).ne hs.xp.ne') (mul_ne_zero (neg_ne_zero.mpr (scalar_nonzero C.ε_ne)) hs.yp.ne')
    (by simpa only [Equiscale,Dominated.neg_left,Dominated.neg_right] using hs.toBasic.dc_size C)
    (by simpa only [Equiscale,Dominated.neg_left,Dominated.neg_right] using hs.toBasic.lc_size C)
  rw [neg_neg] at hu hv
  exact ⟨_,_,hu.mul_right _,hv.mul_right _,by simpa only [mul_assoc] using hw,
    by simpa only [mul_assoc] using hr⟩

end Hierarchy.Family

end STLC3
