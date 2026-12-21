/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Calibrated
variable (h : G.Calibrated T o)
include h

lemma rows (hc : G.charge ≲ₐ T.S) (i : Fin n) (g : (T.seg G i).Regular u) :
    (T.site G i u).Rows (T.sample G i u (G.l i)) := by
  have hu := g.range.filter_mono tiny_le
  have hb := h.bracket_rows i hu (G.l i)
  refine ⟨hb.1,?_,?_,h.price_first i g,h.price_second i hu,.inr (h.no_vertical i hu).1⟩
  · rw [h.scale]; exact hb.2
  by_cases hm : G.l i ∈ T.marked G
  · obtain ⟨_,hd,hx,hj⟩ := h.minor i _ hu (h.faint i hu hm)
    exact h.charge_minor i hu hd hx hj
  exact (h.charge_major hc i hu).trans (h.high i hu hm)

lemma bounds (hc : G.charge ≲ₐ T.S) (i : Fin n) (g : (T.seg G i).Regular u) :
    (T.seg G i).Bounds u := by
  have hu := g.range.filter_mono tiny_le
  exact ⟨g,h.core i g,h.letter i hu _,h.cost_bound i hu,h.moving_speed i hu,
    h.parameter i hu,h.rows hc i g,(h.offset i g).budget_rows (h.lag_bound i g)
      (h.core i g).lower (h.charge_second hc i hu) (h.rows hc i g),h.curve_bound i hu,
    h.derivative i hu _ 1⟩

lemma checked (hm : (T.marked G).Nonempty) (i : Fin n) (m : ℕ) :
    (T.seg G i).Checked G.Y T.clock m := by
  refine ⟨h.parameters i,h.span_pos i,h.solves i,fun b => unit_known (T.d b),h.field,
    fun _ hk hu => h.bounds (h.charge hm) i (h.regular_at i hk hu),?_,
    fun _ hk hu b k => h.level i (h.regular_at i hk hu) b k.val⟩
  intro u _ hu b
  have hv := hu.filter_mono tiny_le
  refine ⟨h.letter i hv b,(h.bracket_rows i hv b).1,?_⟩
  change _ * (T.site G i u).πE ≲ₐ 1
  rw [(h.no_vertical i hv).2,mul_zero]
  exact no_size _

end Calibrated
end Transport.FlowWord

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Fits
variable (h : G.Fits T o)
include h

lemma unmarked {D : Value tiny} (hp : 0 < D) (hd : D ≲ₐ 1) (hm : ∀ b, T.d b ≲ₐ D)
    (i : Fin n) (g : (T.seg G i).Regular u) : (T.seg G i).Unmarked u D := by
  have hu := g.range.filter_mono tiny_le
  refine ⟨g,h.core i g,T.axial G i,hp,hd,?_,h.letter i hu _,
    (h.vertical_derivative i hu _ 0).trans (hm _),h.moving_speed i hu,
    h.letter_cost i hu (hm _)⟩
  change (T.site G i u).Ee ≲ₐ D
  rw [(h.no_vertical i hu).1]
  exact no_size _

lemma positive_slot (c : κ) (hm : ∀ b, T.d b ≲ₐ T.d c) (i : Fin n) (m : ℕ) :
    (T.seg G i).Positive G.Y T.clock (T.clock c) m := by
  refine ⟨h.parameters i,h.span_pos i,h.solves i,unit_known _,fun b => unit_known (T.d b),
    h.field,?_,?_,?_⟩
  · intro u hk hu
    rw [h.clock]
    exact h.unmarked (h.dpos c) (h.dsmall c) hm i (h.regular_at i hk hu)
  · intro u _ hu b
    rw [h.clock]
    have hv := hu.filter_mono tiny_le
    exact ⟨h.letter i hv b,(h.vertical_derivative i hv b 0).trans (hm b)⟩
  intro u hk hu b k
  rw [h.clock]
  exact ⟨h.level i (h.regular_at i hk hu) b k.val,
    (h.vertical_derivative i (hu.filter_mono tiny_le) b _).trans (hm b)⟩

end Fits
end Transport.FlowWord

end STLC3
