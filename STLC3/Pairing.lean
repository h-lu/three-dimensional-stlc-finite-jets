/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Costate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
  {l : ℝ} {x : Plane} {L : Plane →L[ℝ] ℝ} {s : State × ℝ} {w v : Plan m}
  {i : Label m × ℝ} {t : ℝ}

namespace PriceData

structure Optimal (D : PriceData X) (F : Frame) (b : ℝ≥0) (l : ℝ)
    (x : Plane) (s : State × ℝ) (w : Plan m) : Prop where
  source : s ∈ D.S
  layout : w.layout = D.L
  pos : w.Positive
  time : w.time ≤ D.T
  eq : F.objective b l x (w.record X s) = D.value F b l x

lemma optimal_exists (D : PriceData X) (F : Frame) (b : ℝ≥0) (l : ℝ) (x : Plane) :
    ∃ s w, D.Optimal F b l x s w := by
  obtain ⟨s,hs,w,hw,hp,ht,he⟩ := D.attained_plan F b l x
  exact ⟨s,w,hs,hw,hp,ht,he⟩

namespace Optimal

lemma minimizes (h : D.Optimal F b l x s w) : D.Minimizes F b l x (w.record X s) :=
  ⟨⟨s,h.source,w,h.layout,h.pos,h.time,rfl⟩,h.eq⟩

lemma fits (h : D.Optimal F b l x s w) : w.Fits D.B D.δ s.1 :=
  D.fits h.source h.pos h.time

lemma time_le_cost (h : D.Optimal F b l x s w) : w.time ≤ w.cost :=
  h.pos.time_le_cost (by rw [h.layout]; exact D.prices)

lemma price_factor (h : D.Optimal F b l x s (w ++ (i,t) :: v)) : 1 ≤ i.2 := by
  apply D.prices
  rw [← h.layout,Plan.layout_append]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem initial (h : D.Optimal F b l x s w) (hd : HasFDerivAt (D.value F b l) L x)
    {f : ℝ → State × ℝ} {u : State} (h₀ : f 0 = s)
    (hf : HasDerivAt (fun t => (f t).1) u 0) (hs : ∀ᶠ r in 𝓝 (0:ℝ), f r ∈ D.S) :
    w.pull X (F.normal L) s.1 u = 0 := by
  have he := h.fits.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf
    (by rw [h₀])
  have h₁ := h.minimizes.stationarity hd (p := fun r => w.record X (f r)) (by rw [h₀]) he
    (hasDerivAt_const _ w.cost) (by
      filter_upwards [hs] with r hr
      exact ⟨_,hr,w,h.layout,h.pos,h.time,rfl⟩)
  rw [mul_zero,add_zero] at h₁
  exact h₁

theorem at_end (h : D.Optimal F b l x s (w ++ (i,t) :: v))
    (hd : HasFDerivAt (D.value F b l) L x)
    (ht : Plan.time (w ++ (i,t) :: v) < D.T) :
    let q := X.evolve (corner_cube i.1) t (w.finish X s.1);
    -(l*i.2) ≤ v.pull X (F.normal L) q (X.vertex i.1 q) ∧
      (0 < t → v.pull X (F.normal L) q (X.vertex i.1 q) = -(l*i.2)) := by
  let p := fun r : ℝ => Plan.record (w ++ (i,t+r) :: v) X s
  have hp : p 0 = Plan.record (w ++ (i,t) :: v) X s := by simp [p]
  have hc : HasDerivAt (fun r => (p r).2.1) i.2 0 := by
    simp only [p,Plan.record,Plan.cost_append,Plan.cost_cons]
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_add t).const_mul i.2).add_const v.cost).const_add
      w.cost
  obtain ⟨hw,hv⟩ := Plan.pos_append.mp h.pos
  obtain ⟨hn,hv⟩ := Plan.pos_cons.mp hv
  change 0 ≤ t at hn
  have hh : ∀ᶠ r in 𝓝 (0:ℝ), 0 ≤ t+r → p r ∈ D.candidates := by
    have hm : ∀ᶠ r in 𝓝 (0:ℝ), Plan.time (w ++ (i,t+r) :: v) < D.T :=
      (show ContinuousAt (fun r : ℝ => Plan.time (w ++ (i,t+r) :: v)) 0 by
        simp only [Plan.time_append,Plan.time_cons]
        fun_prop).eventually (gt_mem_nhds (by simpa using ht))
    filter_upwards [hm] with r hr hn'
    refine ⟨s,h.source,w ++ (i,t+r) :: v,?_,by simp [hw,hv,hn'],hr.le,rfl⟩
    rw [← h.layout,Plan.layout_append,Plan.layout_append]
    rfl
  constructor
  · have h₁ := h.minimizes.one_sided hd hp h.fits.duration_deriv hc (by
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hr'
      exact hr (add_nonneg hn (show 0 < r from hr').le))
    exact neg_le_iff_add_nonneg.mpr h₁
  · intro ht'
    have h₁ := h.minimizes.stationarity hd hp h.fits.duration_deriv hc (by
      filter_upwards [hh,lt_mem_nhds (neg_neg_of_pos ht')] with r hr hr'
      exact hr (by linarith))
    exact eq_neg_of_add_eq_zero_left h₁

theorem pairing (h : D.Optimal F b l x s (w ++ (i,t) :: v))
    (hd : HasFDerivAt (D.value F b l) L x)
    (ht : Plan.time (w ++ (i,t) :: v) < D.T) {r : ℝ} (hr : r ∈ Icc 0 t) :
    let q := X.evolve (corner_cube i.1) r (w.finish X s.1)
    let p := Plan.pull ((i,t-r) :: v) X (F.normal L) q;
    -(l*i.2) ≤ p (X.vertex i.1 q) ∧ (0 < t → p (X.vertex i.1 q) = -(l*i.2)) := by
  dsimp only
  rw [h.fits.rest.own_segment _ hr]
  exact h.at_end hd ht

end Optimal
end PriceData
end STLC3
