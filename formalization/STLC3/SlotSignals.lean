/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripBand
public import STLC3.SlotLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

section Read
variable (B : Slot)

def reading (W : Field) (t : ℝ → ℝ) (z : Domain) :=
  jet (B.field W t z.1) ((B.body z.1).q z)
def played := B.reading B.V B.d
def coefficient (W : Field) (t : ℝ → ℝ) (z : Domain) := (B.point z).a (B.reading W t z)
def speed := B.coefficient B.V B.d
def S (z : Domain) := (B.point z).S (B.played z)
def P (z : Domain) := (B.point z).P
def g (z : Domain) := B.σ z.1*|B.S z|+|B.P z|
def e (s : ℝ) := B.ξ s/B.σ s
def Z (W : Field) (t : ℝ → ℝ) (k : ℕ) (z : Domain) :=
  B.σ z.1^k*(B.body z.1).payment (ad (B.ref z.1) (B.field W t z.1) (k+1)) z

def slope (f : Domain → ℝ) (z : Domain) :=
  deriv (fun v => f (z.1,v)) z.2/B.span z.1

def band (Y : κ → Field) (d : κ → ℝ → ℝ) (n : ℕ) : Band Domain (κ × Fin n) where
  lo z := B.speed z / 2 / B.σ z.1
  hi z := 2*B.speed z / B.σ z.1
  rate j := B.slope (B.Z (Y j.1) (d j.1) j.2.val)
  slope j := B.Z (Y j.1) (d j.1) (j.2.val+1)
  error j z := |B.Z (Y j.1) (d j.1) j.2.val z| + B.speed z/B.σ z.1*B.g z + B.e z.1

lemma Z_along (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) (k : ℕ) :
    along tiny (fun s => B.Z W t k (path u s)) =
      (B.atArc u).σ^k*(B.atArc u).val (B.probe W t (k+1) u) := by
  unfold Z
  rw [along_mul,along_pow]
  rfl

lemma Z_zero (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) :
    along tiny (fun s => B.Z W t 0 (path u s)) = (B.atArc u).F (B.sample W t u) := by
  rw [Z_along,pow_zero,one_mul,probe_one]

lemma Z_one (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) :
    along tiny (fun s => B.Z W t 1 (path u s)) =
      (B.atArc u).σ*(B.atArc u).val (B.probe W t 2 u) := by rw [Z_along,pow_one]

lemma g_along (u : ℝ → ℝ) :
    along tiny (fun s => B.g (path u s)) =
      (B.atArc u).σ*|(B.atArc u).S (B.active u)|+|(B.atArc u).P| := by
  unfold g
  rw [along_add,along_mul,along_abs,along_abs]
  rfl

lemma slope_eq {r : ℝ} (ht : B.span z.1 ≠ 0)
    (hd : HasDerivAt (fun v => f (z.1,v)) (B.span z.1*r) z.2) :
    B.slope f z = r := by
  rw [slope,hd.deriv,mul_div_cancel_left₀ _ ht]

end Read
end Slot
end Transport
end STLC3
