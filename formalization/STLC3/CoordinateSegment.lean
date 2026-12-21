/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonotoneChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

lemma Section.coords (h : Section Y I (t,a,z)) :
    Y.T (I (t,a,z)) = t ∧ Y.A (I (t,a,z)) = a ∧ Y.Z (I (t,a,z)) = z :=
  ⟨congrArg Prod.fst h.hit,congrArg (fun p : Space => p.2.1) h.hit,
    congrArg (fun p : Space => p.2.2) h.hit⟩

structure Leg (X : System m) (i : Label m) (Y : Coordinates) (x : State) (s : ℝ) : Prop where
  motion : HasDerivAt (flow X i x) (X.vertex i (flow X i x s)) s
  time : HasDerivAt (Y.T ∘ flow X i x) (rate X i Y.T (flow X i x s)) s
  axis : HasDerivAt (Y.A ∘ flow X i x) (rate X i Y.A (flow X i x s)) s
  height : HasDerivAt (Y.Z ∘ flow X i x) (rate X i Y.Z (flow X i x s)) s

lemma leg (X : System m) (i : Label m) (Y : Coordinates) :
    ∀ᶠ p in 𝓝 (0:ℝ × State), Leg X i Y p.2 p.1 := by
  filter_upwards [X.evolve_deriv (corner_cube i),measured X i Y.time,
    measured X i Y.axis,measured X i Y.height] with p hd ht ha hz
  exact ⟨hd,ht,ha,hz⟩

structure Segment (X : System m) (i j : Label m) (Y : Coordinates)
    (x : State) (D : ℝ) : Prop where
  start : ∀ l, flow X l x 0 = x
  left : ∀ s ∈ Icc 0 D, Leg X i Y x s
  right : ∀ s ∈ Icc 0 D, Leg X j Y x s
  fixed : ∀ s ∈ Icc 0 D, ∀ᶠ r in 𝓝 s, Y.T (flow X i x r) = Y.T x ∧
    Y.Z (flow X i x r) = Y.Z x ∧ Y.A (flow X j x r) = Y.A x

variable (G : Chart X i j)

lemma Chart.segment : ∀ᶠ D in 𝓝[>] (0:ℝ),
    OnStrip G.C (fun w => Segment X i j G.Y (G.I w) D) := by
  have h₀ : ∀ᶠ x in 𝓝 (0:State), ∀ l, flow X l x 0 = x := by
    filter_upwards [X.evolve_zero_time] with x hx l
    exact hx _
  have hf : ∀ᶠ p in 𝓝 (0:ℝ × State), ∀ᶠ r in 𝓝 p.1,
      G.Y.T (flow X i p.2 r) = G.Y.T p.2 ∧ G.Y.Z (flow X i p.2 r) = G.Y.Z p.2 ∧
      G.Y.A (flow X j p.2 r) = G.Y.A p.2 := by
    filter_upwards [(G.hold_t.and (G.hold_z.and G.hold_a)).eventually_nhds] with p hp
    have h : Tendsto (fun r => (r,p.2)) (𝓝 p.1) (𝓝 p) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact h.eventually hp
  have h := (continuousAt_snd (p := (0:ℝ × State))).eventually h₀ |>.and
    ((leg X i G.Y).and ((leg X j G.Y).and hf))
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [Ioo_mem_nhdsGT hδ] with D hD
  unfold OnStrip
  filter_upwards [G.small δ hδ] with t ht a ha z hz
  have hv (s : ℝ) (hs : s ∈ Icc 0 D) := he (s,G.I (t,a,z)) (by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact ⟨hs.2.trans_lt hD.2,ht a ha z hz⟩)
  exact ⟨(hv _ ⟨le_rfl,hD.1.le⟩).1,fun s hs => (hv s hs).2.1,
    fun s hs => (hv s hs).2.2.1,fun s hs => (hv s hs).2.2.2⟩

lemma Chart.axis_step : ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ a ∈ Icc 0 (2*t), ∀ b ∈ Icc 0 (2*t), a < b → ∀ z : ℝ, |z| ≤ G.C*t →
    ∃ s ∈ Ioc 0 D, flow X i (G.I (t,a,z)) s = G.I (t,b,z) := by
  filter_upwards [G.segment,self_mem_nhdsWithin] with D hD hd
  change 0 < D at hd
  filter_upwards [hD,G.rates,G.vanish.eventually (gt_mem_nhds (half_pos hd))]
    with t hs hr hu a ha b hb hab z hz
  let p := flow X i (G.I (t,a,z))
  let x := G.Y.A ∘ p
  let e := fun w => G.I (t,w,z)
  have hseg := hs a ha z hz
  have hsec (w) (hw : w ∈ Icc a b) := hr w ⟨ha.1.trans hw.1,hw.2.trans hb.2⟩ z hz
  obtain ⟨ht,h₀,hz₀⟩ := (hr a ha z hz).sectionAt.coords
  have hp₀ : p 0 = e a := hseg.start _
  refine Traverse.line (e := e) (p := p) (x := x) hd hab ?_
    (fun s hs => (hseg.left s hs).motion.continuousAt.continuousWithinAt)
    (fun s hs => (hseg.left s hs).axis.continuousAt.continuousWithinAt)
    hp₀ ((congrArg G.Y.A hp₀).trans h₀) ?_
  · intro r hr
    exact ((hsec r hr).sectionAt.analytic.continuousAt.comp (f := fun w => (t,w,z))
      (continuousAt_const.prodMk_nhds (continuousAt_id.prodMk_nhds continuousAt_const))).continuousWithinAt
  intro s hs hx he
  have hh := hsec _ hx
  have hl := hseg.left s hs
  refine ⟨?_,rate X i G.Y.A (p s),?_,?_,hl.axis⟩
  · have hp : Tendsto p (𝓝 s) (𝓝 (G.I (t,x s,z))) :=
      by change Tendsto p _ (𝓝 (e (x s))); rw [← he]; exact hl.motion.continuousAt
    filter_upwards [hp.eventually hh.sectionAt.inverse,hseg.fixed s hs] with r hi hf
    change G.I (G.Y.T (p r),x r,G.Y.Z (p r)) = p r at hi
    rw [hf.1.trans ht,hf.2.1.trans hz₀] at hi
    exact hi.symm
  · rw [he]; exact hh.axis
  · rw [he]
    have hv := mul_le_mul_of_nonneg_left (show 2 * G.ρ t ≤ D by linarith)
      hh.axis.le
    change b-a ≤ rate X i G.Y.A (G.I (t,x s,z)) * D
    linarith [hh.axis_bound,ha.1,hb.2]

end MonotoneChart
end STLC3
