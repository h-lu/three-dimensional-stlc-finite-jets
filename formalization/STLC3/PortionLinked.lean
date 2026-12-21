/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentSwitch
public import STLC3.PortionJoin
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

open SecondOrder Sheet

def Linked (B : Portion κ n) :=
  ∀ i j : Fin n, i.val+1 = j.val → ∀ᶠ s in 𝓝[>] (0:ℝ),
    (B.A i).q (s,1) = (B.A j).q (s,0) ∧ (B.A i).p (s,1) = (B.A j).p (s,0)

def state (B : Portion κ n) (i : Fin n) (z : Domain) := ((B.slot i).body z.1).q z

def Connected (B : Portion κ n) (s : ℝ) :=
  ∀ i j : Fin n, i.val+1 = j.val →
    B.state i (s,1) = B.state j (s,0) ∧
    (B.slot i).point (s,1) = (B.slot j).point (s,0)

lemma point_eq (hi : (B.slot i).At (s,1)) (hj : (B.slot j).At (s,0))
    (he : ∀ᶠ t in 𝓝 s, (B.A i).q (t,1) = (B.A j).q (t,0) ∧
      (B.A i).p (t,1) = (B.A j).p (t,0)) :
    B.state i (s,1) = B.state j (s,0) ∧
    (B.slot i).point (s,1) = (B.slot j).point (s,0) := by
  have hq : (fun t => ((B.slot i).body s).q (t,1)) =ᶠ[𝓝 s]
      (fun t => ((B.slot j).body s).q (t,0)) :=
    he.mono fun _ ht => congrArg (B.L s) ht.1
  have hp : (fun t => ((B.slot i).body s).p (t,1)) =ᶠ[𝓝 s]
      (fun t => ((B.slot j).body s).p (t,0)) :=
    he.mono fun _ ht => congrArg
      (fun p : Axis => B.c s • p.comp (B.L s).symm.toContinuousLinearMap) ht.2
  have ha := hi.basis.state
  have hb := hj.basis.state
  have hc := hi.basis.dual
  have hd := hj.basis.dual
  refine ⟨hq.self_of_nhds,?_⟩
  have hx : ((B.slot i).body s).q (s,1) = ((B.slot j).body s).q (s,0) := hq.self_of_nhds
  have hy : ((B.slot i).body s).p (s,1) = ((B.slot j).body s).p (s,0) := hp.self_of_nhds
  simp only [Slot.point,based,Sheet.point,firstRow,secondRow,delta_eq ha,
    delta_eq hb,delta_eq hc,delta_eq hd,hq.deriv_eq,hp.deriv_eq,hx,hy]
  rfl

lemma Linked.connected (h : B.Linked)
    (hc : ∀ i, (B.slot i).Checked B.Y B.d m) : ∀ᶠ s in tiny, B.Connected s := by
  apply Eventually.filter_mono tiny_le
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases he : i.val+1=j.val
  · filter_upwards [right_open (h i j he),(hc i).all,(hc j).all] with s hs hi hj _
    exact point_eq (hi _ (right_mem_Icc.mpr zero_le_one))
      (hj _ (left_mem_Icc.mpr zero_le_one)) hs
  exact Eventually.of_forall fun _ hh => (he hh).elim

def coeff (B : Portion κ n) (r : κ) (i : Fin n) :=
  (B.slot i).coefficient (B.Y r) (B.d r)
def price (B : Portion κ n) (i : Fin n) := (B.slot i).P
def signal (B : Portion κ n) (r : κ) (k : ℕ) (i : Fin n) :=
  (B.slot i).Z (B.Y r) (B.d r) k

namespace Connected
variable (h : B.Connected s)
include h

lemma coeff (r : κ) : Meets (B.coeff r) s := by
  intro i j he
  change ((B.slot i).point (s,1)).a (jet _ (B.state i (s,1))) =
    ((B.slot j).point (s,0)).a (jet _ (B.state j (s,0)))
  rw [(h i j he).1,(h i j he).2]
  rfl

lemma price : Meets B.price s :=
  fun i j he => congrArg Point.P (h i j he).2

lemma signal (r : κ) (k : ℕ) : Meets (B.signal r k) s := by
  intro i j he
  let V := ad (units (B.L s) (B.d B.E s) (B.Y B.E)) (units (B.L s) (B.d r s) (B.Y r)) (k+1)
  change B.σ s^k*((B.slot i).point (s,1)).p (V (B.state i (s,1))) =
    B.σ s^k*((B.slot j).point (s,0)).p (V (B.state j (s,0)))
  rw [(h i j he).1,(h i j he).2]

end Connected
end Portion
end Transport
end STLC3
