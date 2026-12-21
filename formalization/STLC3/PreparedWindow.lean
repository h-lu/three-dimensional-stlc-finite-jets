/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}

variable {rev : Bool} {γ : ℝ}


structure Prepared (V : Ultrafilter β) (D : β → Row) : Prop where
  corridor : Corridor V D
  size : Stable V (view D Row.width)
  height : Stable V (view D Row.d)
  positive : ∀ᶠ i in V, 0 < (D i).d 0
  fee : ∀ᶠ i in V, 0 < (D i).fee
  cost : Tendsto (fun i => (D i).fee / (D i).L 0) (V : Filter β) (𝓝 0)
  band : ∀ᶠ z in box V ℝ, Band (D z.1) z.2
  eligible : ∀ᶠ z in box V ℝ, (D z.1).eligible z.2
  rapid : Rapid V D

lemma Corridor.setFee (h : Corridor V D) (f : β → ℝ) :
    Corridor V (fun i => (D i).setFee (f i)) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,ha,hm,hl,hr,hv,hp,hn⟩ := h
  exact ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,ha,hm,hl,hr,hv,hp,hn⟩

theorem Tight.prepare (H : Tight V D b) (hr : Rapid V D)
    (hs : Stable V (view D Row.width)) (hp : Stable V (view D Row.peak)) :
    Prepared V (Row.priced ∘ D) := by
  have hc := H.passage
  have hv := H.slices.valued hp
  have he := H.slices.closed hc
  refine ⟨hc.setFee (Row.price ∘ D),hs,H.drive.height,H.drive.positive,?_,?_,?_,?_,hr⟩
  · filter_upwards [(box_zero V ℝ).eventually H.slices.sectionAt,
      (box_zero V ℝ).eventually H.slices.peaks] with i hi hp
    exact mul_pos (by norm_num : (0:ℝ) < 7/10) (hi.positive.trans_le (hp.centre hi.arc))
  · have ht := (H.peak_small.comp (box_zero V ℝ)).const_mul (7/10)
    rw [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun _ => (mul_div_assoc _ _ _).symm)
  · filter_upwards [hv,H.slices.peaks,H.slices.sectionAt,he] with z hz hp hs he
    exact hz.band (b := b) ⟨hs.positive,hs.interior,hs.limited,hs.safe,hs.west,hs.east⟩
      ⟨hp.upper,hp.attains⟩ ⟨he.left,he.right⟩
  obtain ⟨γ,hγ,hh⟩ := hr
  filter_upwards [hv,H.slices.peaks,H.slices.sectionAt,he,H.slices.regular,hh]
    with z hz hp hs he ha hh
  exact hz.eligible (b := b) ⟨hs.positive,hs.interior,hs.limited,hs.safe,hs.west,hs.east⟩
    ⟨ha.clock,ha.vertical⟩ ⟨hp.upper,hp.attains⟩ ⟨he.left,he.right⟩ hγ hh

theorem Channel.split (H : Channel V D b)
    (hs : Stable V (view D Row.width)) (hp : Stable V (view D Row.peak)) :
    Window V D plain (Row.centreD ∘ D) ∨ Prepared V (Row.priced ∘ D) := by
  by_cases hl : Room V D false
  · exact .inl (hl.window H.drive)
  by_cases hr : Room V D true
  · exact .inl (hr.window H.drive)
  have hh : Tight V D b := ⟨H,hl,hr⟩
  by_cases h : Rapid V D
  · exact .inr (hh.prepare h hs hp)
  exact .inl (hh.stopped h)

end Comparison
end STLC3
