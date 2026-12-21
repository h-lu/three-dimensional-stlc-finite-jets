/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


/-- Upper comparison allowing an additive term of smaller order than the last argument. -/
def Slack (x y z : R) := ∃ e, e ≪ₐ z ∧ x ≤ y+e

namespace Slack

lemma of_le (h : x ≤ y) (z : R) : Slack x y z := ⟨0,no_cost _,by rwa [add_zero]⟩
omit [IsStrictOrderedRing R] in
lemma of_error (h : x-y ≪ₐ z) : Slack x y z := ⟨_,h,(add_sub_cancel _ _).symm.le⟩

lemma trans (h : Slack x y z) (g : Slack y u z) : Slack x u z := by
  obtain ⟨e,he,hh⟩ := h
  obtain ⟨d,hd,hg⟩ := g
  exact ⟨d+e,hd.add he,by rw [← add_assoc]; exact hh.trans (add_le_add_left hg _)⟩

lemma scale (h : Slack x y z) (hz : z ≲ₐ w) : Slack x y w := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨_,he.trans hz,hh⟩

lemma add (h : Slack x y z) (g : Slack u v z) : Slack (x+u) (y+v) z := by
  obtain ⟨e,he,hh⟩ := h
  obtain ⟨d,hd,hg⟩ := g
  exact ⟨e+d,he.add hd,by rw [add_add_add_comm]; exact add_le_add hh hg⟩

lemma mul (h : Slack x y z) (ha : 0 ≤ a) : Slack (a*x) (a*y) (a*z) := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨_,he.mul_left a,by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hh ha⟩

lemma sub (h : Slack x y z) (g : Slack u v z) : Slack (x-v) (y-u) z := by
  obtain ⟨e,he,hh⟩ := h
  obtain ⟨d,hd,hg⟩ := g
  exact ⟨e+d,he.add hd,by linarith⟩

lemma weak (h : Slack x y z) (hx : 0 ≤ x) (hy : y ≲ₐ w) (hz : z ≲ₐ w) : x ≲ₐ w := by
  obtain ⟨e,he,hh⟩ := h
  exact (below hx hh).trans (hy.add (he.weak.trans hz))

lemma small (h : Slack x y z) (hx : 0 ≤ x) (hy : y ≪ₐ w) (hz : z ≲ₐ w) : x ≪ₐ w := by
  obtain ⟨e,he,hh⟩ := h
  exact (below hx hh).faint (hy.add (he.trans hz))

lemma both (h : Slack x y z) (g : Slack y x z) : x-y ≪ₐ z := by
  rcases le_total x y with hh|hh
  · obtain ⟨_,he,hu⟩ := g
    exact Faint.reverse ((below (sub_nonneg.mpr hh) (by linarith)).faint he)
  obtain ⟨_,he,hu⟩ := h
  exact (below (sub_nonneg.mpr hh) (by linarith)).faint he

lemma strict (h : Slack x y z) (hy : y < x) : x-y ≪ₐ z :=
  h.both (of_le hy.le _)

end Slack

def Under (x y : R) := 0 ≤ x ∧ Slack x y y

namespace Under

lemma of_le (hx : 0 ≤ x) (hy : x ≤ y) : Under x y := ⟨hx,Slack.of_le hy _⟩
omit [IsStrictOrderedRing R] in
lemma of_equiv (hx : 0 ≤ x) (hy : x ∼ₐ y) : Under x y := ⟨hx,Slack.of_error hy.error⟩

lemma weak (h : Under x y) : x ≲ₐ y := h.2.weak h.1 (same _) (same _)

lemma trans (h : Under x y) (g : Under y z) : Under x z :=
  ⟨h.1,(h.2.scale g.weak).trans g.2⟩

lemma equiv (h : Under x y) (g : Under y x) : x ∼ₐ y :=
  h.2.both (g.2.scale h.weak)

end Under
end Scale

end STLC3
