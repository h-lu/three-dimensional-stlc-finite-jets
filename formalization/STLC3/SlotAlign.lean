/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
namespace Visit
variable {w : f.Visit}

def AtSlot.pick (_hj : w.AtSlot j) : f.Pick j where
  path s := (w.base s,w.pre s j)
  analytic := w.analytic.prod (component w.regular j)
  zero := by simp [w.zero,w.init,Prod.zero_eq_mk]
  inside := by
    filter_upwards [w.pos,w.chosen] with s hs ht
    exact ⟨hs,ht.1 j,ht.2.1 j⟩

lemma AtSlot.match_spent (hj : w.AtSlot j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), spent j (f.dur (w.base s)) (w.pre s j) = w.pre s := by
  filter_upwards [hj] with s hs
  ext l
  rw [spent_eq]
  rcases lt_trichotomy l j with h|rfl|h
  · rw [ite_eq_left h,← w.full,Pi.add_apply,hs.2 l h,add_zero]
  · simp
  rw [ite_eq_right h.not_gt,ite_eq_right h.ne',hs.1 l h]

lemma AtSlot.match_q (hj : w.AtSlot j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), hj.pick.visit.q s = w.q s := by
  filter_upwards [hj.match_spent] with s hs
  exact congrArg (endpoint i X (f.start (w.base s))) hs

lemma AtSlot.match_cross (hj : w.AtSlot j) (V : Field) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), hj.pick.visit.cross V s = w.cross V s := by
  filter_upwards [right_open hj.match_q,hj.match_q] with s hs ht
  have he : hj.pick.visit.plane =ᶠ[𝓝 s] w.plane :=
    hs.mono fun _ h => congrArg F.P h
  rw [cross,cross,ht,radial,radial,he.deriv_eq]

end Visit
namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma sign_at {w : f.Visit} (hw : w.AtSlot j) (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.turnSign j * w.cross (X.vertex (i j)) s := by
  let a := hw.pick
  filter_upwards [a.visit.right.eventually (A.sign_slot hj),a.inside,a.positive,
    a.cross_eq,hw.match_cross (X.vertex (i j))] with s hs ht hp he hq
  rw [← hq,he,mul_left_comm]
  exact mul_pos hp (hs _ ht.2)

lemma sign_raised {w : f.Visit} (hw : w.AtSlot j) (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.turnSign j * w.liftCross (X.vertex (i j)) s := by
  filter_upwards [A.sign_at hw hj,A.crossing (w.slot_negative A.actual hw hj)] with s hs ht
  exact same_sign hs (by rw [mul_comm]; exact ht.1)

end Scene
end Hierarchy.Family
end STLC3
