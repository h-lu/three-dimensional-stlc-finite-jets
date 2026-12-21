/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordClock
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

variable {r x y t d a σ : ℝ} {j} {l : Fin n}


def duration (s : ℝ) := ∑ j, f.dur s j

def walk (s x : ℝ) := endpoint i X (f.start s) (allocation (f.dur s) x)

lemma walk_at (h : 0 ≤ f.dur s) (hr : r ∈ Icc 0 (f.dur s j)) :
    f.walk s (tick (f.dur s) j.val+r) = f.strip j (s,r) := by
  rw [walk,allocation_eq h hr]
  rfl

lemma walk_on (h : 0 ≤ f.dur s)
    (hx : x ∈ Icc (tick (f.dur s) j.val) (tick (f.dur s) j.val+f.dur s j)) :
    f.walk s x = f.strip j (s,x-tick (f.dur s) j.val) := by
  rw [walk,allocation_range h hx]
  rfl

lemma times_small {p : Times n × Times n × State → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc 0 (f.dur s), p (u,f.dur s-u,f.start s) := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp h
  have ht := f.dur_analytic.continuousAt.tendsto.norm
  have ha := f.start_analytic.continuousAt.tendsto.norm
  rw [f.dur_zero,norm_zero] at ht
  rw [f.start_zero,norm_zero] at ha
  filter_upwards [(ht.eventually_lt_const hδ).filter_mono nhdsWithin_le_nhds,
    (ha.eventually_lt_const hδ).filter_mono nhdsWithin_le_nhds] with s hs hh u hu
  have hm (v : Times n) (hv : v ∈ Icc 0 (f.dur s)) : ‖v‖ < δ := by
    apply lt_of_le_of_lt _ hs
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    have hi : 0 ≤ v k := hv.1 k
    rw [Real.norm_of_nonneg hi]
    exact (hv.2 k).trans ((le_abs_self _).trans (norm_le_pi_norm (f.dur s) k))
  apply he
  rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def]
  exact max_lt (hm _ hu) (max_lt (hm _ ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩) hh)

lemma walk_cont : ∀ᶠ s in 𝓝[>] (0:ℝ), Continuous (f.walk s) := by
  have h := f.times_small (p := fun z => AnalyticAt ℝ (flow i X) (z.1,z.2.2))
    ((show Tendsto (fun z : Times n × Times n × State => (z.1,z.2.2)) (𝓝 0) (𝓝 0)
      from continuousAt_fst.tendsto.prodMk_nhds
        (continuousAt_snd.tendsto.comp continuousAt_snd.tendsto)).eventually
          (flow_analytic i X).eventually_analyticAt)
  filter_upwards [h,f.dur_nonneg] with s hs ht
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hs _ (allocation_bound ht x)).continuousAt.comp (f := fun t => (allocation (f.dur s) t,f.start s))
    ((allocation_cont (f.dur s)).continuousAt.prodMk_nhds continuousAt_const)

lemma walk_small {p : State → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, p (f.walk s x) := by
  have ht : Tendsto (fun z : Times n × Times n × State => (z.1,z.2.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.comp continuousAt_snd.tendsto)
  have he := f.times_small (p := fun z => p (flow i X (z.1,z.2.2)))
    (ht.eventually ((flow_limit i X).eventually h))
  filter_upwards [he,f.dur_nonneg] with s hs h₁ x
  exact hs _ (allocation_bound h₁ x)

end Hierarchy.Family
end STLC3
