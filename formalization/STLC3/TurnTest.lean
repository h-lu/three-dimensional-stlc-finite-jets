/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingleHinge
public import STLC3.PriceDerivative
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


open Hinge Param PrefixForm
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ} {j' : Fin n}


def Tests (f : Family B D F i X univ K) (j j' : Fin n) (σ u v : Value tiny) :=
  ∀ᶠ s in tiny, f.Tested s j j' (Scale.repr σ s) (Scale.repr u s) (Scale.repr v s)

def twist (f : Family B D F i X univ K) (j j' : Fin n) := along tiny (fun s => f.skew s j j')
def interim (f : Family B D F i X univ K) (j j' : Fin n) := along tiny (fun s => f.intervening s j j')

def Rates.power (g : f.Rates) (j : Fin n) : ℝ := ((g.degree-g.lagAt j:ℕ) : ℝ)

lemma Rates.power_pos (g : f.Rates) (j : Fin n) : 0 < g.power j := by
  have h := g.small j
  unfold power
  exact_mod_cast (show 0 < g.degree - g.lagAt j by omega)

lemma Rates.direct (g : f.Rates) (j : Fin n) :
    f.directRate j = scalar tiny (g.power j)*f.slotCharge j := by
  have hd : (0:ℝ) < g.degree := by exact_mod_cast g.pos
  apply along_eq.mpr
  filter_upwards [g.derivative.filter_mono tiny_le] with s hs
  have he := hs j
  rw [ratio,div_mul_eq_mul_div] at he
  exact (div_left_inj₀ hd.ne').mp he

variable {σ x y M : Value tiny}

theorem Tests.evaluate (ht : f.Tests j j' σ x y)
    (h : f.Realizes P Q b c) (hj : f.Live j) (hj' : f.Live j') (e : j < j') :
    σ*(σ*f.hat j + (f.directRate j*x + f.directRate j'*y)) +
      (σ*f.bill j + (f.slotCharge j*x + f.slotCharge j'*y)) *
        (σ*f.rowLoss j + (x*f.rowFee j + y*f.rowFee j')) ≤
      x*y*f.twist j j' - σ*(y*f.interim j j') := by
  have hl := (ht.and ((h.test hj hj' e).filter_mono tiny_le)).mono fun s h =>
    h.2 (Scale.repr σ s) (Scale.repr x s) (Scale.repr y s) h.1
  rw [← along_repr σ,← along_repr x,← along_repr y]
  exact along_le.mpr hl

end Hierarchy.Family

end STLC3
