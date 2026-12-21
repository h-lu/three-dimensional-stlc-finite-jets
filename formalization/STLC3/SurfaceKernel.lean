/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Hinge Param PrefixForm
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ} {j' : Fin n}


lemma Observation.surface_min (o : f.Observation P Q b c s)
    (h : f.moving.Regular i X (f.center s)) (ht : (f.priced s).time < P.T)
    (hs : ∀ᶠ r in 𝓝 s, ∃ w, (f.start r,w) ∈ P.S)
    (v : ℝ × Times n) (ha : Times.Active (f.dur s) v.2)
    (hp : F.P ((f.extended s h).D v) = 0) : 0 ≤ (f.extended s h).H v v := by
  apply o.forward.optimal.minimizes.kernel o.derivative
    (show AnalyticAt ℝ f.surface (f.center s) from h.analytic) Times.finish.symm hp
    (c := charge (f.coeffs s) v.2)
  filter_upwards [feasible o.forward.optimal ht ha,(SecondOrder.along_tendsto s v.1).eventually hs]
    with r hr hu
  obtain ⟨z,hz⟩ := hu
  exact ⟨_,Times.offer o.forward.optimal hz hr,Times.finish,affine_cost i _ _ _ _⟩

lemma Realizes.surface_min (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g : f.moving.Regular i X (f.center s),
      ∀ v : ℝ × Times n, Times.Active (f.dur s) v.2 → F.P ((f.extended s g).D v) = 0 →
        0 ≤ (f.extended s g).H v v := by
  filter_upwards [h.observe,right_open h.source,h.time_zero.eventually_lt_const P.pos]
    with s ho hs ht
  obtain ⟨o⟩ := ho
  exact fun g => o.surface_min g ht hs

lemma Realizes.switch_min (h : f.Realizes P Q b c) (hj : f.Live j) (hj' : f.Live j') :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g : f.moving.Regular i X (f.center s),
      ∀ σ l r : ℝ, let A := f.extended s g; let v := A.variation j j' σ l r
        F.P (A.D v) = 0 → 0 ≤ A.H v v := by
  filter_upwards [h.surface_min,Visit.after_part f j,Visit.after_speed f j,
    f.speed_active,f.live_iff] with s hs hp he ha hl g σ l r
  refine hs g _ ?_
  intro y hy
  have hv := Times.unit_active ((hl j).mp hj) y hy
  have hw := Times.unit_active ((hl j').mp hj') y hy
  simp only [Data.variation,hp g,Prod.snd_add,Pi.add_apply]
  change σ • radial (Visit.after f j).pre s y + l • Times.unit j y + r • Times.unit j' y = 0
  simp [hv,hw,he y,ha y hy]

end Hierarchy.Family

end STLC3
