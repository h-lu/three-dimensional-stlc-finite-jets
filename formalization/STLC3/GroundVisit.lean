/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowOrderPair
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

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius

open Singular MonotoneChart.Channel
variable {H₀ A₀ : ℝ → ℝ}

open Coupled ArcFlow
variable {G : Ground F}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem ground (w : f.Visit) : ∃ G : Ground F,
    G.Q = w.raised ∧ G.N = w.normal ∧ G.price = w.price := by
  obtain ⟨L⟩ := A.arc w
  obtain ⟨q,hq⟩ := w.raised_leading L A.actual A.width
    (A.penalty.trans (by linarith [show 0 < (b:ℝ) from A.width]))
  have hh := hq.clm (A := fun _ => F.P) analyticAt_const
  have hh' : Leading L.k w.plane (F.P q) :=
    hh.congr (Eventually.of_forall fun s => w.raised_P s)
  have hN : w.normal 0 (F.point 0 1) = 1 := by simp [w.normal_zero,Frame.normal]
  exact ⟨⟨w.raised,w.normal,w.price,L.k,q,L.pos,hq,(hh'.unique L.leading).trans_ne L.ne,
    w.normal_analytic,hN,w.normal_tangent A.actual,(from_analytic w.price_analytic).known,
    w.price_pos A.actual⟩,rfl,rfl,rfl⟩

theorem visible (hs : HasStill X R) (hv : v ∈ X.still) (hn : w.Negative (X.velocity v))
    (he : G.Q = w.raised) : G.Visible (X.velocity v) := by
  have hp := w.protected_arc A.actual A.penalty A.pieces.options_mem A.reserve
  intro a ha
  obtain ⟨l,u,hu,hl,h₀⟩ := hn.residual_lead A.actual (X.velocity_analytic v) ha
  obtain ⟨_,hh⟩ := hn.price_lead A.actual (X.velocity_analytic v) hl
  have hc := hp.contact w.raised_analytic w.raised_zero
    (hs.allows hv _ _ _ _) ha hl hh
  obtain ⟨hu',_⟩ := Visit.normal_estimate A.actual hu h₀ hc
  exact ⟨l,u,he.symm ▸ hl,hu'⟩

theorem leg (hs : HasStill X R) (hv : v ∈ X.still) (hn : w.Negative (X.velocity v))
    (he : G.Q = w.raised) (hd : G.N = w.normal) (hp : G.price = w.price) :
    Nonempty (Leg G X v) := by
  apply Ground.leg hv.2.1 hv.2.2 _ (A.visible hs hv hn he)
  obtain ⟨d,hd',hh⟩ := hn.raised A.actual (X.velocity_analytic v)
  refine ⟨d/4,by positivity,?_⟩
  filter_upwards [hh] with s hg
  rw [hp,Ground.drop,hd,he]
  change d/4 * w.price s ≤ w.drop (X.velocity v) s
  linarith only [hg.1,hg.2.1]

theorem strokes (hs : HasStill X R) (hu : u ∈ X.still) (hv : v ∈ X.still)
    (h : w.Conflict (X.velocity u) (X.velocity v)) :
    ∃ (G : Ground F) (L : Leg G X u) (J : Leg G X v),
      G.Q = w.raised ∧ G.price = w.price ∧
      MonotoneChart.area F G.axis L.r * MonotoneChart.area F G.axis J.r < 0 := by
  obtain ⟨G,he,hd,hp⟩ := A.ground w
  obtain ⟨L⟩ := A.leg hs hu h.left he hd hp
  obtain ⟨J⟩ := A.leg hs hv h.right he hd hp
  refine ⟨G,L,J,he,hp,L.opposite J ?_⟩
  filter_upwards [h.opposite,w.projected] with s hh hz
  unfold Visit.liftCross at hh
  rw [hz.2] at hh
  rw [Ground.cross,Ground.cross,he]
  exact hh

end Scene
end Hierarchy.Family
end STLC3
