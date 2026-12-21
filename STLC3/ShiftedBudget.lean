/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Site.Offset
open Scale
variable {Ω : Type} {U : Ultrafilter Ω} {A : Site U} {V W : Ω → Jet}
    {r : Ω → ℝ} {x : Value U} (h : A.Offset V r)
include h

/-- The displacement is controlled by elapsed time times the active
coefficient, which also covers slow segments on long intervals. -/
lemma budget_level (hr : along U r*A.a V ≲ₐ A.σ) (hs : 0 < A.σ)
    (hx : x*A.a W ≲ₐ 1) (hy : x*A.b W ≲ₐ 1/A.σ) :
    x*(A.move V r).a W ≲ₐ 1 ∧ x*(A.move V r).b W ≲ₐ 1/A.σ := by
  rw [coord₁,b_shift,mul_sub,mul_left_comm x,mul_div_assoc']
  have hh := (h.coeff.trans hr).mul hy
  rw [mul_div_cancel₀ _ hs.ne'] at hh
  exact ⟨hx.sub hh,hy.over h.factor_unit⟩

lemma budget_rows (hr : along U r*A.a V ≲ₐ A.σ) (hs : 0 < A.σ)
    (hx : A.ξ*A.ψ ≲ₐ 1) (g : A.Rows V) : (A.move V r).Rows V := by
  let K : Ω → Jet := fun i => ⟨bracket (A.B i).E (V i),0⟩
  have he := h.budget_level (x := 1) (W := K) hr hs
    (by rw [one_mul]; exact g.left) (by rw [one_mul]; exact g.right)
  rw [one_mul,one_mul] at he
  refine ⟨he.1,he.2,?_,?_,((h.second_row.mul_left _).trans g.secondRow),?_⟩
  · exact (h.row_product g.priceRow ((h.step.weak.bounded _).mul_bound hx)).trans h.change.close.2
  · apply h.row_product g.firstRow
    have hh := hr.mul g.secondRow
    rwa [mul_div_cancel₀ _ hs.ne'] at hh
  rcases g.extra with hh|hh
  · exact .inl (((h.second_row.mul_left _).trans hh).trans h.change.close.2)
  exact .inr hh

end Transport.Site.Offset

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Fits
variable (h : G.Fits T o)
include h

lemma active_travel (i : Fin n) (hu : Inside u) : G.duration i * G.vx i u (G.l i) ≲ₐ T.R := by
  by_cases he : G.Y (G.l i) 0 = 0
  · exact (h.length i).weak.unit_mul
      ((h.slow_velocity i hu he _).trans (h.horizontal.upper _ _ hu))
  exact (h.fast_duration i he (h.horizontal.upper _ _ left_in)
    (h.horizontal.upper _ _ right_in)).mul_bound (h.velocity _ hu _ _)

lemma budget_at (i : Fin n) (hu : Inside u) :
    along tiny (T.seg G i).span * T.speed G i u (G.l i) ≲ₐ T.σ := by
  rw [h.speed_eq i hu,mul_sub]
  apply Dominated.sub
  · rw [h.span,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (h.dpos _).ne']
    exact (h.active_travel i hu).divisor h.upos.ne'
  exact (h.short_span i).weak.unit_mul (((h.jx i hu).divisor h.upos.ne').mul_bound
    (h.slope_bound i hu _))

lemma budget (B : Set κ) : (T.portion G B).Budget := by
  intro i
  have he : along tiny (T.portion G B).σ = T.σ := h.σactual
  rw [he]
  exact h.budget_at i left_in

lemma offset (i : Fin n) (g : (T.seg G i).Regular u) :
    (T.site G i u).Offset (T.sample G i u (G.l i)) ((T.seg G i).lag u) :=
  ⟨h.moving_speed _ (g.range.filter_mono tiny_le),h.slope_bound _ (g.range.filter_mono tiny_le) _,
    g.step⟩

lemma lag_bound (i : Fin n) (g : (T.seg G i).Regular u) :
    along tiny ((T.seg G i).lag u) * T.speed G i u (G.l i) ≲ₐ (T.site G i u).σ := by
  rw [h.scale]
  exact (g.length.weak.mul_right _).trans (h.budget_at i (g.range.filter_mono tiny_le))

lemma level (i : Fin n) (g : (T.seg G i).Regular u) (b : κ) (k : ℕ) :
    (T.seg G i).Level u (G.Y b) (T.clock b) k := by
  have hu := g.range.filter_mono tiny_le
  have he := h.probe_coordinates i hu b k
  have hh := (h.offset i g).budget_level (W := T.probe G i u b (k+1)) (x := (T.site G i u).σ^k)
    (h.lag_bound i g) (h.core i g).lower (by rw [h.scale]; exact he.1)
    (by rw [h.scale]; exact he.2)
  exact ⟨hh.1,hh.2,h.derivative i hu b _⟩

end Fits
end Transport.FlowWord

end STLC3
