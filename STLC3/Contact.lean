/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Orbit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Orbit
variable {m k n : ℕ} {X : System m} {P : Axis} {i j : Label m}
  {x : ℝ → ℝ} {c : ℝ} {v : State} (G : X.Orbit P i)

lemma travel (hx : Leading n x c) (hn : 0 < n) :
    Leading n (fun s => G.time (x s)) (c*(X.speed P i)⁻¹) := by
  simpa only [mul_one,pow_one,smul_eq_mul] using G.time_leading.comp hx hn

lemma out (hx : Leading n x c) (hn : 0 < n) (hc : 0 < c*(X.speed P i)⁻¹) :
    Word.Arc [(i,fun s => G.time (x s))] := by
  have ht := G.travel hx hn
  exact Word.Arc.single i ht.analytic (ht.at_zero hn) ((ht.pos hc).mono fun _ h => h.le)

lemma back (hx : Leading n x c) (hn : 0 < n) (hc : c*(X.speed P i)⁻¹ < 0) :
    Word.Arc [(i,fun s => -G.time (x s))] := by
  have ht := (G.travel hx hn).neg
  exact Word.Arc.single i ht.analytic (ht.at_zero hn) ((ht.pos (neg_pos.mpr hc)).mono fun _ h => h.le)

/-- Return along the comparison orbit with analytic times. The difference
can be evaluated before this last leg, even for moving comparison points. -/
theorem return_difference {w : Word m ℝ} (hw : w.Arc)
    (hx : Leading n x c) (hn : 0 < n) (hc : c*(X.speed P i)⁻¹ < 0)
    (h : Leading k (fun s => X.run w s 0 - G.q (x s)) v) : X.AtOrder k v := by
  have hb := G.back hx hn hc
  have hq : AnalyticAt ℝ G.q (x 0) := by rw [hx.at_zero hn]; exact G.q_analytic
  have he := run_difference (X := X) (a := fun s => X.run w s 0) (b := G.q ∘ x) hb.based
    (X.run0_analytic hw.based) (hq.comp hx.analytic) (X.run_zero hw.based)
    (by simp [hx.at_zero hn]) h
  refine ⟨_,hw.append hb,he.congr ?_⟩
  have ht := hx.analytic.continuousAt.tendsto
  rw [hx.at_zero hn] at ht
  filter_upwards [ht.eventually G.inverse] with s hs
  rw [run_append]
  change X.evolve (corner_cube i) (-G.time (x s)) (X.run w s 0) -
    X.evolve (corner_cube i) (-G.time (x s)) (G.q (x s)) = _
  rw [hs,sub_zero]
  rfl

variable (H : X.Orbit P j)

lemma transverse (h : Leading k (fun x => G.q x - H.q x) v) : P v = 0 := by
  apply (h.map P).unique
  apply (Leading.zero k).congr
  filter_upwards [G.hit,H.hit] with x hg hh
  rw [map_sub]
  exact (sub_eq_zero.mpr (hg.trans hh.symm)).symm

theorem contact_pos (hi : 0 < X.speed P i) (hj : X.speed P j < 0)
    (h : Leading k (fun x => G.q x - H.q x) v) : X.AtOrder k v :=
  H.return_difference
    (G.out Leading.id one_pos (by simpa using inv_pos.mpr hi))
    Leading.id one_pos (by simpa using inv_lt_zero.mpr hj) h

theorem contact_neg (hi : 0 < X.speed P i) (hj : X.speed P j < 0)
    (h : Leading k (fun x => G.q x - H.q x) v) : X.AtOrder k ((-1:ℝ)^(k+1) • v) := by
  have hx : Leading 1 (fun t : ℝ => -t) (-1) := Leading.id.neg
  apply G.return_difference
    (H.out hx one_pos (by simpa using inv_lt_zero.mpr hj)) hx one_pos
    (by simpa using inv_pos.mpr hi)
  change Leading k (fun s => H.q (-s) - G.q (-s)) _
  simpa only [neg_sub,pow_succ,mul_neg_one,neg_smul] using h.reverse.neg

theorem contact (hi : 0 < X.speed P i) (hj : X.speed P j < 0)
    (h : Leading k (fun x => G.q x - H.q x) v) (hv : v ≠ 0) :
    X.WordCone v ∧ X.WordCone ((-1:ℝ)^(k+1) • v) ∧ P v = 0 := by
  have hk := h.positive hv (by simp)
  exact ⟨⟨k,hk,G.contact_pos H hi hj h⟩,⟨k,hk,G.contact_neg H hi hj h⟩,G.transverse H h⟩

end System.Orbit
end STLC3
