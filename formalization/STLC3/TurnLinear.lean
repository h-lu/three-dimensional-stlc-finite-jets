/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnKernel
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {e a b : Value tiny}

lemma Report.freeze (h : S.Report P) (hv : P.Valid) (hi : d ∈ P.roles)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : C.unit d S*S.z ≪ₐ R) :
    S.Frozen (C.vector d.1) (C.unit d S) R := by
  have hu := ((h.role d hi).units h.toBasic).mono (C.unit_size (hv.speed hi) S).1
  apply hu.freeze h.toBasic hv.ready C hm hy hz.weak _ (h.regular _)
  have hx := (hu.first h.toBasic C).mul_right S.px
  have hf := (hu.plane h.toBasic C hv.ready (hz.weak.trans hy)).1.mul_right S.py
  have hh := add_diff (h.scaled_height hi hg hz).weak ((scalar_size _ _).unit_mul hg)
  rw [pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  exact ((hx.trans (S.xp_size.trans hm)).add (hf.trans (S.yp_size.trans hm))).add hh

lemma Frozen.linear {u v : Value tiny} (h : S.Frozen Y a R) (g : S.Frozen W e R)
    (hx : a*S.vx Y-u*S.x ≪ₐ S.x) (hy : a*S.vy Y-v*S.y ≪ₐ S.y)
    (hz : e*S.pay (push W eZ) ≪ₐ 1) :
    a*e*S.pairVs Y W - (u*(e*S.x*S.pay (push W eX)) +
      v*(e*S.y*S.pay (push W eY))) ≪ₐ R := by
  have h₁ := hx.mul_right (e*S.pay (push W eX))
  have h₂ := hy.mul_right (e*S.pay (push W eY))
  rw [show S.x*(e*S.pay (push W eX)) = e*S.x*S.pay (push W eX) by ring] at h₁
  rw [show S.y*(e*S.pay (push W eY)) = e*S.y*S.pay (push W eY) by ring] at h₂
  rw [pairVs_eq]
  convert ((h₁.trans g.rx).add (h₂.trans g.ry)).add (h.z.mul_small hz) using 1
  ring

lemma Report.h_cross (h : S.Report P) (hv : P.Valid)
    (hi : (i,true) ∈ P.roles) (hj : (j,false) ∈ P.roles)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : C.d₀ i S*S.z ≪ₐ R) (hz' : C.l₀ j S*S.z ≪ₐ R) :
    C.d₀ i S*C.l₀ j S*S.bracket (C.vector i) (C.vector j) -
      C.sign*(C.l₀ j S*S.x*S.pay (push (C.vector j) eX) +
        C.d₀ i S*S.y*S.pay (push (C.vector i) eY)) ≪ₐ R := by
  have hd := h.freeze hv hi hm hg hy hz
  have hl := h.freeze hv hj hm hg hy hz'
  have hx := hd.linear hl ((h.d_speed hv hi).error.trans (C.sign_unit _).1)
    (v := 0) (by rw [zero_mul,sub_zero]; exact h.d_drift hv hi (hz.trans hy))
    ((h.unit hv hj).mul_bound (h.toBasic.pay_bound C _ _))
  have ht := hl.linear hd (u := 0) (by rw [zero_mul,sub_zero]; exact h.l_drift hv hj)
    ((h.l_speed hv hj (hz'.trans hy)).error.trans (by rw [neg_mul,Dominated.neg_left]; exact
      (C.sign_unit _).1)) ((h.unit hv hi).mul_bound (h.toBasic.pay_bound C _ _))
  simp only [zero_mul,zero_add,add_zero,Lens.d₀,Lens.l₀,bracket] at hx ht ⊢
  convert hx.sub ht using 1
  ring

end Spot
end FastSector

end STLC3
