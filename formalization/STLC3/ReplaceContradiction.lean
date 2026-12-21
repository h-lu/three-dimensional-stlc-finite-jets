/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceUpper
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


theorem improvement (hk : H.Economical K) (G : Spare i V y x)
    (hd : (f.spot C y 1).Basic) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (hm : M ≲ₐ J.amount (f.spot C x 1))
    (hp : 0 < J.amount (f.spot C x 1)) (ha : 0 < J.a)
    (hx : (f.spot C x 1).x ≪ₐ (f.spot C y 1).x) (hx' : (f.spot C z 0).x ≪ₐ (f.spot C x 1).x)
    (hy : (f.spot C y 1).y ≪ₐ (f.spot C x 1).y) (hz : (f.spot C y 1).z ≪ₐ M)
    (ht : f.slotCharge x*(f.spot C y 1).x ≪ₐ M) (hb : f.paid y ≪ₐ M) : False := by
  obtain ⟨ρ,hc⟩ := hk V C (i x) J ha
  have hf := (hx.weak.mul_left _).faint ht
  have h := W.initial A
  have he := (W.final A).toBasic
  have hl := W.pay_lower A U hs hf hm hp ha
  have hv := (W.hold A U hs hf).level
  have hv' := (W.arrive A U hs hf).finish.level
  have hw := (hm.trans (((W.large U).bound h.toReport h.member).trans h.height_bound)).faint h.thin
  obtain ⟨D₀⟩ := Spot.detour hc.positive W.neg h (W.large U) ha hp ⟨hs.height,hm⟩
    hv hd hy hz he (W.passage_level A)
  have ha' := G.swap_compare D₀ h hd he hc.positive hx hx' A W.ordered W.neg hs.height hw hv'
  have hh := G.pay_upper D₀ h hd ha hc hx hx' hp hs.fee ht hb
  exact J.strict ha hp (mul_pos h.pos h.positive) hm ((hl.trans ha').trans hh)

end Passage
end Node
end Hierarchy.Family

end STLC3
