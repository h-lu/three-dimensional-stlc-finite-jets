/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxialBounds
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

namespace Fast
variable (h : G.Fast e o) (p : G.Sizes o R S)
include h p

lemma axial_control (he : R * G.charge ≲ₐ S) (hc : ∀ i, G.duration i * G.charge ≪ₐ S)
    (i : Fin n) (hu : Inside u) : G.px i u ≲ₐ S/R := by
  obtain ⟨a,ha⟩ := h.occurs e
  have hm := Fast.axial_solid p
  have hz : G.px a 0 ≲ₐ S/R :=
    (h.px_cost ha).trans (Dominated.into_ratio (by rw [mul_comm]; exact he) p.horizontal.pos.ne')
  obtain ⟨j,w,hw,hj⟩ := (h.dual_trace G.F.ex).highest_at a
  let P := G.px j (fun _ => w)
  have hh (l : Fin n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : G.px l (fun _ => t) ≲ₐ P := by
    simpa only [mag_real,Dominated.abs_left,Dominated.abs_right] using! hj l t ht
  suffices hb : P ≲ₐ S/R from
    real_strip ((h.dual_trace G.F.ex).analytic i) hm (fun t ht => (hh i t ht).trans hb) hu
  by_contra hn
  have ht := (smaller hn).weak
  have hd : P - G.px a 0 ≪ₐ P := by
    apply real_travel (h.dual_trace G.F.ex) (hm.trans ht) _ j a (fixed_inside hw) left_in
    intro l t h₁
    rw [h.px_rate l h₁,pay_coords,mul_add,mul_add]
    have hx := h.analytic_reading (ad_analytic (h.field e) (h.field (G.l l)) 1)
      l (fixed_inside h₁) G.F.X₁
    have hy := h.rate_paid p hc l (fixed_inside h₁) (h.order (G.l l)).components.1
    have hz' := h.rate_paid p hc l (fixed_inside h₁) (h.order (G.l l)).components.2
    simp only [← mul_assoc,Faint,abs_neg]
    exact ((((h.length l).mul_bound hx).bounded _).trans (hh l t h₁) |>.add
      ((hy.mul_bound (h.p_bound l (fixed_inside h₁) G.F.ey)).trans ht)).add
      ((hz'.mul_bound (h.p_bound l (fixed_inside h₁) G.F.ez)).trans ht)
  exact hn (hd.reverse.close.2.trans hz)

end Fast
end Transport.FlowWord

end STLC3
