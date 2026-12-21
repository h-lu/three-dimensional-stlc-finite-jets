/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchOrder
public import STLC3.PortionSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {f : Fin n → Domain → ℝ}

structure Marks (B : Portion κ n) : Prop where
  some : B.marked.Nonempty
  low : ∀ i, B.l i ∈ B.marked → B.speed i 0 ≲ₐ along tiny B.σ
  high : ∀ i, B.l i ∉ B.marked → 1 ≲ₐ B.speed i 0

def strict (B : Portion κ n) (i j : Fin n) :=
  0 < reward (B.speed i 1) (B.speed j 0) (B.bracket i j) ∧
    along tiny B.ξ ≪ₐ reward (B.speed i 1) (B.speed j 0) (B.bracket i j)

def weak (B : Portion κ n) (i j : Fin n) :=
  max (B.bracket i j) 0 ≲ₐ along tiny B.ξ

def good (B : Portion κ n) (i j : Fin n) :=
  (B.l i ∈ B.marked ∨ B.l j ∈ B.marked → B.strict i j) ∧
    (B.l i ∉ B.marked → B.l j ∉ B.marked → B.weak i j)

def Clean (B : Portion κ n) := ∀ i j : Fin n, i.val+1 = j.val → B.good i j

namespace Profile
variable (H : B.Profile m)

lemma comparable (x : Place n (Value tiny)) :
    H.tape.speed x ≲ₐ B.speed x.slot 0 ∧ B.speed x.slot 0 ≲ₐ H.tape.speed x := by
  have p : Slot.Range (fun _ => 0) x.frac :=
    ⟨inside_iff.mpr (left_mem_Icc.mpr zero_le_one),x.inside,
      (inside_iff.mp x.inside).1⟩
  exact ((H.geometry.checked x.slot).stable (H.geometry.length _) p p.start p.stop).close

lemma low (hm : B.Marks) (hx : H.tape.l x ∈ H.tape.marked) :
    H.tape.speed x ≲ₐ H.tape.σ :=
  (H.comparable x).1.trans (hm.low _ hx)

lemma high (hm : B.Marks) (hx : H.tape.l x ∉ H.tape.marked) :
    1 ≲ₐ H.tape.speed x :=
  (hm.high _ hx).trans (H.comparable x).2

lemma order (hm : B.Marks) (hc : B.Clean) (hs : IntervalChain.Switch H.tape.l x y) :
    (H.tape.l x ∈ H.tape.marked ∨ H.tape.l y ∈ H.tape.marked →
      H.tape.S y < H.tape.S x ∧ H.tape.ξ ≪ₐ H.tape.speed x^2*(H.tape.S x-H.tape.S y) ∧
        H.tape.ξ ≪ₐ H.tape.speed y^2*(H.tape.S x-H.tape.S y)) ∧
    (H.tape.l x ∉ H.tape.marked → H.tape.l y ∉ H.tape.marked →
      max (H.tape.S y-H.tape.S x) 0 ≲ₐ H.tape.ξ) := by
  have he := jump_of_switch (l := B.l) hs
  have h₁ := H.speed_read (x := x) (v := 1) he.2.1
  have h₂ := H.speed_read (x := y) (v := 0) he.2.2
  have h₃ := H.S_read (x := x) (v := 1) he.2.1
  have h₄ := H.S_read (x := y) (v := 0) he.2.2
  have hp := H.moving x
  have hq := H.moving y
  rw [h₁] at hp
  rw [h₂] at hq
  rw [h₁,h₂,h₃,h₄]
  have ht := H.geometry.switch he.1
  have hn := hc _ _ he.1
  constructor
  · intro ha
    exact strict_order hp hq ht (hn.1 ha).1 (hn.1 ha).2
  intro hx hy
  have hl := H.high hm hx
  have hr := H.high hm hy
  rw [h₁] at hl
  rw [h₂] at hr
  exact weak_order hp hq hl hr ht (hn.2 hx hy)

theorem adjusted_tape (i : Fin n) (hb : B.Budget) (hm : B.Marks) (hc : B.Clean) :
    ∃ f, H.tape.Adjusted f := by
  choose f hp hcl hf hv using H.adjusted
  refine ⟨f,Place.chained H.geometry.reduced,H.peaks,H.pmax,hm.some,H.fee i,H.unit i,H.upper i,
    H.geometry.short,H.geometry.positive.total_nn,H.ref,H.bounded,H.moving,
    fun _ => H.low hm,fun _ => H.high hm,?_,fun _ _ _ _ => H.mono,fun _ _ _ => H.joint,
    fun r _ _ _ hx _ hy => H.spread r hx hy,
    fun _ _ => H.stable,fun _ _ => H.travel,?_,fun _ _ => H.order hm hc,
    fun _ => H.pivot,H.zero,hp,hcl,hf,hv,?_,?_⟩
  · exact fun _ _ h => ⟨H.nonnegative h,H.whole_mass hb h⟩
  · exact fun _ _ h => H.change (jump_of_switch (l := B.l) h)
  · exact fun _ _ h _ _ => H.integral h
  exact fun _ _ h hs _ _ _ => H.shift h hs

end Profile
end Portion
end Transport
end STLC3
