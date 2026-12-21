/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StopBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit)

abbrev two := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))

/-- Every reserved insertion followed by the selected suffix is compared
with the selected reverse optimizer. Parameters on the two sides vary
independently. -/
lemma splice (h : f.Realizes G.left G.right b c) (hb : α ≤ b) (hg : G.Reserved R) :
    ∀ᶠ z in two, let t := z.1; let s := z.2
      ∀ y : State, ‖y‖ ≤ G.left.δ/2 →
      R (G.left.T,w.q t,y) →
      F.gain α ((w.down s).finish X y) (f.stop (w.base s)) <
        f.tolerance (w.base s) * f.price (w.base s) := by
  filter_upwards [(w.fitted h).prod_inl _,(w.right.eventually h.observe).prod_inl _,
    (w.fitted h).prod_inr _,(w.fitted_near h).prod_inr _,
    (w.right.eventually h.observe).prod_inr _] with ⟨t,s⟩ ht ot hs hu os _ _ y hy hv
  obtain ⟨a⟩ := ot
  obtain ⟨o⟩ := os
  rw [← w.up_eq] at hv
  have hm := hg ht.1 (w.up_length _).le ht.2.2.1 (hu y hy) (w.down_length _).le hs.2.2.2 hv
  exact o.barrier hb (r := (f.start (w.base t),a.weight)) a.forward.optimal.source hm

lemma transport_gain (h : f.Realizes G.left G.right b c) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : State, ‖y‖ ≤ G.left.δ/2 →
      F.gain α y (w.q s) ≤ F.gain α ((w.down s).finish X y) (f.stop (w.base s)) +
        d * ‖y-w.q s‖ := by
  have ht := (w.down_time h).const_mul (F.penaltyNorm α*G.left.B.K*2)
  rw [mul_zero] at ht
  filter_upwards [w.fitted h,w.fitted_near h,w.down_eq,ht.eventually_le_const hd]
    with s hs hu he hl y hy
  have hh := (hu y hy).transport hs.2.1
  have hv : (w.down s).finish X (w.q s) = f.stop (w.base s) := Times.finish.trans he
  rw [hv] at hh
  have hh' := F.gain_lower (x := (w.down s).finish X y) (y := f.stop (w.base s))
    (e := G.left.B.K*(2*‖y-w.q s‖)*(w.down s).time) (d := 0) (p := y) (q := w.q s) G.penalty.le le_rfl
    (by rw [map_zero,sub_zero]; exact hh)
  unfold Frame.gain at *
  linarith only [hh',mul_le_mul_of_nonneg_right hl (norm_nonneg (y-w.q s))]

lemma barrier (h : f.Realizes G.left G.right b c) (hb : α ≤ b) (hg : G.Reserved R)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z in two, let t := z.1; let s := z.2
      ∀ y : State, ‖y‖ ≤ G.left.δ/2 →
      R (G.left.T,w.q t,y) →
      F.gain α y (w.q s) < f.tolerance (w.base s) * f.price (w.base s) + d * ‖y-w.q s‖ := by
  filter_upwards [w.splice h hb hg,(w.transport_gain h hd).prod_inr _] with z hs hu _ _ y hy hv
  exact (hu y hy).trans_lt (add_lt_add_left (hs y hy hv) _)

end Visit
end Hierarchy.Family
end STLC3
