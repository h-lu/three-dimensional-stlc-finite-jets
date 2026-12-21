/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateGraph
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

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

namespace Chart
open STLC3.System
variable {P : System.Supply X} {τ : ℝ}

def Reaches (S : Set State) (t a h : ℝ) :=
  ∃ z : ℝ, |z| ≤ G.C*t ∧ z < h ∧ G.I (t,a,z) ∈ S

def Test (A H : ℝ → ℝ) :=
  Position.Test G.k (fun _ => 0) (fun t => 2*t) G.C A H

def Covers (P : X.Supply) :=
  ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ A H, G.Test A H → ∀ᶠ T in 𝓝[>] (0:ℝ),
    G.Reaches (P.sets τ) T (A T) (height H T)

def extensions (P : X.Supply) : X.Supply :=
  P.union ((P.append (corner_cube i)).union (P.append (corner_cube j)))

lemma switch : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (P : X.Supply) (A H B Z : ℝ → ℝ),
    G.Test A H → Lane B → Position.Actual G.k G.C G.M B Z →
    (∀ᶠ t in 𝓝[>] (0:ℝ), G.graph B Z t ∈ P.sets τ) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), height Z t < height H t ∧
      ∀ a ∈ uIcc (A t) (B t), Position.row G.k t (H t) a < speed H t) →
    ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < A T →
      G.Reaches ((extensions (i := i) (j := j) P).sets τ) T (A T) (height H T) := by
  filter_upwards [G.axis_step,G.time_step] with τ hi hj P A H B Z hA hB hZ hp hh
  have ha := Lane.of_test hA
  filter_upwards [hi,hj H hA.high,ha.inside,ha.mono,hB.mono,hB.leave,Motion.short_ioc hB.inside,
    Motion.short_ioc (G.height_bound hZ),Motion.short_ioc hp,Motion.short_ioc hh,
    self_mem_nhdsWithin] with T hf ht he hm hn hl hb hz hq hv hT hpos
  have hu : T ∈ Ioc 0 T := ⟨hT,le_rfl⟩
  rcases lt_trichotomy (B T) (A T) with h|h|h
  · obtain ⟨s,hs,hs'⟩ := hf _ (hb T hu) _ he h _ (hz T hu)
    refine ⟨_,hz T hu,(hv T hu).1,Or.inr (Or.inl ?_)⟩
    rw [← hs']
    exact P.add _ (hq T hu) (Ioc_subset_Icc_self hs)
  · refine ⟨_,hz T hu,(hv T hu).1,Or.inl ?_⟩
    rw [← h]
    exact hq T hu
  obtain ⟨t,htt,hb'⟩ := hl _ ⟨hpos,h⟩
  have hs : t ∈ Ioc 0 T := ⟨htt.1,htt.2.le⟩
  have hgate (r : ℝ) (hr : r ∈ Icc t T) :
      A T ≤ 2*r ∧ Position.row G.k r (H r) (A T) < speed H r := by
    have hr' : r ∈ Ioc 0 T := ⟨htt.1.trans_le hr.1,hr.2⟩
    have h₁ := hm.1 hr' hu hr.2
    have h₂ := hb'.symm.trans_le (hn.1 hs hr' hr.1)
    exact ⟨h₂.trans (hb r hr').2,(hv r hr').2 _ (mem_uIcc_of_le h₁ h₂)⟩
  obtain ⟨s,hss,w,hw,hw',hw''⟩ := ht _ htt _ hpos.le hgate _ (hz _ hs) (hv _ hs).1.le
  refine ⟨w,hw,hw',Or.inr (Or.inr ?_)⟩
  rw [← hw'',← hb']
  exact P.add _ (hq _ hs) (Ioc_subset_Icc_self hss)

end Chart
end MonotoneChart
end STLC3
