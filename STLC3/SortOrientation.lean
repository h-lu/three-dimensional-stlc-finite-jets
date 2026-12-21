/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortRemainder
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

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

namespace Comparison
variable (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W


include A

lemma cancel_left (U : h.Reads g J) (U' : h.Reads g L₀)
    (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (he : (entryAt f C z) ≪ₐ M) (hh : L₀.amount (f.spot C z 0) ≪ₐ M) :
    J.amount (f.spot C x 1)+(amountAt f C x) ≪ₐ M ∧ Slack 0 (scalar tiny (J.key.2:ℝ)*J.amount (f.spot C x 1)) M := by
  have hc := W.connection A U U' hs ht he.weak
  change J.amount (f.spot C x 1)+(amountAt f C x)-(L₀.amount (f.spot C z 0)+(entryAt f C z)) ≪ₐ M at hc
  exact ⟨by simpa only [sub_add_cancel] using hc.add (hh.add he),
    (Slack.ge_zero (Faint.unit_mul (scalar_size _ _) hh)).trans
      (W.sort_height A U U' hs ht he.weak)⟩

theorem sign (hk : P.Spread K L) : (P.a:ℝ)*(P.B (i x)) ≤ 0 := by
  by_contra! ha
  obtain ⟨hg,he,_,hv,hn⟩ := W.domination A hk ha.ne' (W.threshold_left A ha)
  have hc := (mul_ne_zero_iff.mp ha.ne').2
  obtain ⟨_,hb⟩ := W.left_scale A hg he hn hc hv
  obtain ⟨J,U⟩ := W.term (i x)
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have hs := W.large_size A U hg (same _)
  have hh := (W.right_faint A hn hc hv hg U').trans hg
  obtain ⟨ht,hu⟩ := W.cancel_left A U U' hs (W.radius A hg (same _)) he hh
  have hj := ((W.large U).powers (W.initial A).toReport W.left.mem hc).2
  have hp : 0 < (J.key.2:ℝ) := Nat.cast_pos.mpr (by unfold Individual.b at hj; omega)
  have hd : Slack (scalar tiny (J.key.2:ℝ)*(amountAt f C x)) 0 (amountAt f C x) := by
    obtain ⟨e,he',h₀⟩ := hu
    have hf := Faint.unit_mul (scalar_size tiny (J.key.2:ℝ)) ht
    rw [mul_add] at hf
    exact ⟨_,hf.add he',by linarith only [h₀]⟩
  exact hp.not_ge (hd.scalar_sign (W.d_pos A))

end Comparison
end Node
end Hierarchy.Family

end STLC3
