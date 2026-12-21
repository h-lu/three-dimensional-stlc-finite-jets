/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnJacobian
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


lemma Report.Tij (h : S.Report P) (hv : P.Valid)
    (hi : (i,true) ∈ P.roles) (hj : (j,false) ∈ P.roles) (ha : P.A i = 0)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : C.d₀ i S*S.z ≪ₐ R) (hz' : C.l₀ j S*S.z ≪ₐ R)
    (hq : S.Q C - (scalar tiny (P.B j)*P.G S + M*C.l₀ j S) ≪ₐ R) :
    C.d₀ i S*C.l₀ j S*S.bracket (C.vector i) (C.vector j) -
      (-C.sign*S.drive P j M) ≪ₐ R := by
  have hh := h.h_jacobian hv hi ha hm hg hz
  have hl := h.l_jacobian hv hj hm hg hy hz' hq
  apply (h.h_cross hv hi hj hm hg hy hz hz').step
  rw [neg_mul,← mul_neg,← mul_sub,add_sub_right_comm]
  exact Faint.unit_mul (scalar_size tiny C.ε) (hl.add hh)

lemma Charged.other_z {τ : Bool} (h : S.Charged P i τ T) (hd : d ∈ P.roles)
    (hp : T ≲ₐ M) (hm : S.mass ≲ₐ R) (ht : M*C.unit d S ≲ₐ R) :
    C.unit d S*S.z ≪ₐ R :=
  h.toBasic.z_error (((h.unit h.valid hd).bounded _).trans hm)
    (((h.budget.trans hp).mul_right _).trans ht).swap

end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Turn
variable (w : S.Turn D P₀ i j T M)
include w


lemma other_mass (hg : P₀.G D ≲ₐ R) (ht : T*C.d₀ i D ≲ₐ R) (hm : M*C.l₀ j D ≲ₐ R) :
    D.mass ≲ₐ R :=
  w.close.symm.mass (no_size _) (w.mass ((w.close.profile P₀).upper.trans hg)
    (((w.close.coord C (i,true)).upper.mul_left _).trans ht)
    (((w.close.coord C (j,false)).upper.mul_left _).trans hm))

lemma bracket_out (ha : P₀.A i = 0) (hg : P₀.G S ≲ₐ R)
    (ht : T*C.d₀ i S ≲ₐ R) (hm : M*C.l₀ j S ≲ₐ R) (hy : R ≲ₐ S.y) :
    C.d₀ i S*C.l₀ j S*S.bracket (C.vector i) (C.vector j) -
      (-C.sign*S.drive P₀ j M) ≪ₐ R := by
  have hb := w.mass hg ht hm
  have hs := w.horizontal
  exact hs.Tij hs.valid hs.member w.lateral.member ha hb hg hy (hs.z_err hb ht)
    (hs.other_z w.lateral.member w.price.1 hb hm) (w.across hg ht hm).2

lemma bracket_in (ha : P₀.A i = 0) (hg : P₀.G D ≲ₐ R)
    (ht : T*C.d₀ i D ≲ₐ R) (hm : M*C.l₀ j D ≲ₐ R) (hy : R ≲ₐ D.y) :
    C.l₀ j D*C.d₀ i D*D.bracket (C.vector j) (C.vector i) -
      C.sign*D.drive P₀ j M ≪ₐ R := by
  have hb := w.other_mass hg ht hm
  have hd := w.lateral
  have he := hd.Tij hd.valid w.horizontal.member hd.member ha hb hg hy
    (hd.other_z w.horizontal.member w.price.2 hb ht) (hd.z_err hb hm)
    (hd.transverse hb hg hm)
  rw [Spot.bracket] at he ⊢
  apply Faint.neg_left.mp
  convert he using 1
  ring

end Turn
end Spot
end FastSector

end STLC3
