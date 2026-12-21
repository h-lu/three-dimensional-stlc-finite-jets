/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastReadings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation Tame.OnStrip Transport
variable {f : ℝ × ℝ → ℝ} {n : ℕ} {p : Fin n → Domain → ℝ}
    {M : Value tiny} {u v : ℝ → ℝ}

lemma real_solid (ha : AnalyticAt ℝ u 0) (hn : along tiny u ≠ 0) : Solid (along tiny u) := by
  have h := solid_mag ha (by rwa [mag_real,abs_ne_zero])
  rw [mag_real] at h
  exact h.trans (Dominated.abs_left.mpr (same _))

lemma real_strip (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w)) (hm : Solid M)
    (h₀ : ∀ w ∈ Icc (0:ℝ) 1, along tiny (fun s => f (s,w)) ≲ₐ M) (hu : Inside u) :
    along tiny (fun s => f (s,u s)) ≲ₐ M := by
  rw [← Dominated.abs_left,← mag_real]
  exact strip_bound h hm (fun w hw => by rw [mag_real,Dominated.abs_left]; exact h₀ w hw) hu

lemma real_strip_small (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w)) (hm : Solid M)
    (h₀ : ∀ w ∈ Icc (0:ℝ) 1, along tiny (fun s => f (s,w)) ≪ₐ M) (hu : Inside u) :
    along tiny (fun s => f (s,u s)) ≪ₐ M := by
  rw [← Faint.abs_left,← mag_real]
  exact strip_small h hm (fun w hw => by rw [mag_real,Faint.abs_left]; exact h₀ w hw) hu

lemma real_travel (h : Matched p) (hm : Solid M)
    (hd : ∀ i w, w ∈ Icc (0:ℝ) 1 → along tiny (fun s => fractionDr (p i) (s,w)) ≪ₐ M)
    (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    along tiny (fun s => p i (s,u s)) - along tiny (fun s => p j (s,v s)) ≪ₐ M := by
  rw [← along_sub,← Faint.abs_left,← mag_real]
  exact h.travel hm (fun i w hw => by rw [mag_real,Faint.abs_left]; exact hd i w hw) i j hu hv

end Scale

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

namespace Fast
variable (h : G.Fast e o)
include h

lemma trace (L : Axis) : Matched (fun i => L ∘ (G.A i).q) := by
  refine ⟨fun i w hw => (L.analyticAt _).comp (h.state i w hw),?_⟩
  intro i j he
  exact ((h.linked i j he).filter_mono tiny_le).mono fun _ hs => congrArg L hs.1

lemma slice (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (L : Axis) :
    AnalyticAt ℝ (L ∘ G.q i (fun _ => w)) 0 :=
  strip_slice ((h.trace L).analytic i _ hw)

lemma coord_rate (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (L : Axis) :
    along tiny (fun s => fractionDr (L ∘ (G.A i).q) (s,w)) =
      G.duration i * G.fieldAt i (fun _ => w) L (G.Y (G.l i)) := by
  apply along_eq.mpr
  filter_upwards [h.moving i (fixed_inside hw)] with s hs
  rw [fractionDr,fderiv_comp _ L.differentiableAt hs.state.differentiableAt,
    L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,hs.ode.self_of_nhds,map_smul]
  rfl

lemma travel (L : Axis) (hm : Solid M)
    (hd : ∀ i w, w ∈ Icc (0:ℝ) 1 →
      G.duration i * G.fieldAt i (fun _ => w) L (G.Y (G.l i)) ≪ₐ M)
    (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    G.coordAt i u L - G.coordAt j v L ≪ₐ M := by
  apply real_travel (h.trace L) hm _ i j hu hv
  intro i w hw
  rw [h.coord_rate i hw]
  exact hd i w hw

lemma highest (a : Fin n) (L : Axis) :
    ∃ i, ∃ w ∈ Icc (0:ℝ) 1, ∀ j z, z ∈ Icc (0:ℝ) 1 →
      G.coordAt j (fun _ => z) L ≲ₐ G.coordAt i (fun _ => w) L := by
  obtain ⟨i,w,hw,he⟩ := (h.trace L).highest_at a
  exact ⟨i,w,hw,fun j z hz => by
    simpa only [mag_real,Dominated.abs_left,Dominated.abs_right] using! he j z hz⟩

end Fast
end Transport.FlowWord

end STLC3
