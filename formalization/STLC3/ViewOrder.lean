/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

variable {H : Fan F X} {M : Set (FastLabel F X)}

namespace View
variable (V : View H)
open Fan

open Scale Tame.Preparation
variable {Q : ℝ → State}

variable {k n : ℕ} {I : List (Label m)} {ν : Power}


def order (i : Label m) : Option ℕ :=
  Classical.epsilon (AxisChoice.Order V.box.D (corner i))

lemma order_spec (hr : AxisChoice.Ready F X) (i : Label m) :
    AxisChoice.Order V.box.D (corner i) (V.order i) :=
  Classical.epsilon_spec (AxisChoice.order hr V.box.straight (v := corner i) (Or.inl ⟨i,rfl⟩))

lemma finite_order (hr : AxisChoice.Ready F X) (ho : V.order i = some k) :
    ∃ c b : ℝ, c ≠ 0 ∧ Leading k (fun s => V.box.D.across (corner i) (s,0)) c ∧
      Leading k (fun s => V.box.D.climb (corner i) (s,0)) b := by
  have hh := V.order_spec hr i
  rw [ho] at hh
  exact hh

lemma infinite_order (hr : AxisChoice.Ready F X) (ho : V.order i = none) :
    ∀ᶠ s in 𝓝 (0:ℝ), V.box.D.pair (corner i) (s,0) = 0 := by
  have hh := V.order_spec hr i
  rw [ho] at hh
  exact hh

lemma ref_order (hr : AxisChoice.Ready F X) : V.order V.ref.val = none := by
  cases ho : V.order V.ref.val with
  | none => rfl
  | some k =>
    obtain ⟨c,b,hc,⟨g,hg,hg₀,he⟩,_⟩ := V.finite_order hr ho
    obtain ⟨s,hs,h₁,h₂,h₃⟩ := (tiny_pos.and ((tiny_limit.eventually he).and
      ((tiny_limit.eventually (hg.continuousAt.eventually (eventually_ne_nhds (hg₀.trans_ne hc)))).and
        (tiny_limit.eventually (V.box.D.core_limit.eventually
          (V.box.D.axis.stationary V.box.D.Y.axis)))))).exists
    have h₄ := h₁.symm.trans h₃
    exact (smul_ne_zero (pow_ne_zero k hs.ne') h₂ h₄).elim

lemma slow_order (hr : AxisChoice.Ready F X) (ho : V.order i = some k)
    (hz : X.vertex i 0 = 0) : 0 < k := by
  by_contra! he
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero he
  obtain ⟨c,b,hc,ha,_⟩ := V.finite_order hr ho
  have hu := V.box.D.still_zero (v := corner i) hz
  apply hc
  exact (ha.unique (Leading.of_analytic ha.analytic)).trans hu.2.1

def size (i : Label m) (Q : ℝ → State) := V.radialOrder (V.order i) Q

@[simp] lemma size_inf (ho : V.order i = none) (Q : ℝ → State) : V.size i Q = 0 := by
  rw [size,radialOrder,ho,AxisChoice.size_none]

lemma size_fin (ho : V.order i = some k) (Q : ℝ → State) : V.size i Q = (V.rad Q)^k := by
  rw [size,radialOrder,ho,AxisChoice.size_some]

end View
end FastSector
end STLC3
