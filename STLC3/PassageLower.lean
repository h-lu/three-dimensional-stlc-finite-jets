/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageEuler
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

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

namespace Passage
variable (W : h.Passage P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {L₀ : Individual C (i z)}
include W

variable (U : h.Reads g J)
include A U


lemma pay_lower (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hm : M ≲ₐ J.amount (f.spot C x 1))
    (hp : 0 < J.amount (f.spot C x 1)) (ha : 0 < J.a) :
    Slack (scalar tiny (1/J.total) *
      (J.amount (f.spot C x 1)+f.slotCharge x*C.l₀ (i x) (f.spot C x 1)))
      ((f.spot C z 0).z+f.paid x) M := by
  let S := f.spot C x 1
  let T := J.amount S + f.slotCharge x*C.l₀ (i x) S
  have hb := W.initial A
  have ho := (J.order hb hp.ne').congr ⟨hm,hs.height⟩
  have he := (W.hold A U hs ht).euler hb.toBasic W.neg ho
  rw [Record.charge_end A C W.left.cell.2] at he
  have hu := f.paid_lower x ho (W.estimate A U hs).1
  have hy := (W.transverse A U hs).reverse.scaled_sub (scalar_size tiny S.ordY)
  have hz := (W.arrive A U hs ht).level.reverse.scaled_sub (scalar_size tiny (J.degree S))
  have hh : scalar tiny S.ordY*T -
      (scalar tiny (J.degree S)*(f.spot C z 0).z+f.bill x) ≪ₐ M := by
    change -f.bill x + scalar tiny S.ordY*S.Q C - scalar tiny (J.degree S)*S.z ≪ₐ M at he
    change scalar tiny S.ordY*T - scalar tiny S.ordY*S.Q C ≪ₐ M at hy
    change scalar tiny (J.degree S)*S.z-scalar tiny (J.degree S)*(f.spot C z 0).z ≪ₐ M at hz
    convert (hy.add he).add hz using 1
    ring
  have hv := (Slack.of_error hh).trans ((Slack.of_le le_rfl _).add hu)
  rw [← mul_add] at hv
  have hn := J.degree_pos hb.toBasic ha
  have hd : 0 < f.slotCharge x*C.l₀ (i x) S := mul_pos hb.pos hb.positive
  exact (Slack.of_le (mul_le_mul_of_nonneg_right (scalar_le.mpr (J.fraction hb.toBasic ha))
    (add_pos hp hd).le) _).trans (hv.ratio hn)

end Passage
end Node
end Hierarchy.Family

end STLC3
