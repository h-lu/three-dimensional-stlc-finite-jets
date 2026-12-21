/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Reverse
public import STLC3.Horizontal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k : ℕ} {X : System m} {v : State} {u : Input m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Word m E}
namespace System

theorem opposite_cancel (X : System m) (hu : InCube u) :
    ∀ᶠ p in 𝓝 (0 : ℝ × State), X.opposite.evolve hu p.1 (X.evolve hu p.1 p.2) = p.2 := by
  have hcl : (0 : ℝ × State) ∈ closure {p : ℝ × State | 0 < p.1} := by
    have ht : Tendsto (fun t : ℝ => (t,(0 : State))) (𝓝[>] 0) (𝓝 (0 : ℝ × State)) :=
      (show ContinuousAt (fun t : ℝ => (t,(0 : State))) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht eventually_mem_nhdsWithin
  apply analytic_identity (X.opposite.evolve_comp_analytic hu (analytic_fst _)
    (X.evolve_analytic hu) rfl (X.evolve_zero hu)) (analytic_snd _)
    (isOpen_lt continuous_const continuous_fst) hcl
  obtain ⟨r,hr,h⟩ := X.evolve_path X.region
  obtain ⟨d,hd,hh⟩ := X.opposite.evolve_actual
  have hd' := (X.evolve_tendsto hu).norm.eventually_le_const (by simpa using hd)
  filter_upwards [closedBall_mem_nhds (0:ℝ × State) (lt_min hr hd),hd'] with p hp he ht
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hp
  change 0 < p.1 at ht
  rw [Real.norm_of_nonneg ht.le] at hp
  obtain ⟨q,hq,hb,heq⟩ := h hu (hp.2.trans (min_le_left _ _))
  have ht' : p.1 ∈ Icc 0 r := ⟨ht.le,hp.1.trans (min_le_left _ _)⟩
  have hrev := (hq.restrict ht').reflect X.region ht.le ((Signal.constant u hu).admissible _)
    (fun _ hs => hb _ ⟨hs.1,hs.2.trans ht'.2⟩)
  change ‖X.evolve hu p.1 p.2‖ ≤ d at he
  change X.opposite.evolve hu p.1 (X.evolve hu p.1 p.2) = p.2
  rw [heq _ ht'] at he ⊢
  rw [hh hu ht.le (hp.1.trans (min_le_right _ _)) he hrev,sub_self,hq.initial]

theorem opposite_evolve (X : System m) (hu : InCube u) :
    ∀ᶠ p in 𝓝 (0 : ℝ × State), X.opposite.evolve hu p.1 p.2 = X.evolve hu (-p.1) p.2 := by
  have ht : Tendsto (fun p : ℝ × State => (-p.1,p.2)) (𝓝 0) (𝓝 0) := by
    simpa using! (show ContinuousAt (fun p : ℝ × State => (-p.1,p.2)) 0 by fun_prop).tendsto
  have hn : Tendsto (fun p : ℝ × State => (p.1,X.evolve hu (-p.1) p.2)) (𝓝 0) (𝓝 0) :=
    (continuousAt_fst (p := (0:ℝ × State))).tendsto.prodMk_nhds ((X.evolve_tendsto hu).comp ht)
  filter_upwards [ht.eventually (X.evolve_inverse hu),hn.eventually (X.opposite_cancel hu)]
    with p hp he
  simp only [neg_neg] at hp
  rw [hp] at he
  exact he

theorem opposite_run (X : System m) (h : w.Based 0) :
    ∀ᶠ p in 𝓝 (0 : E × State),
      X.opposite.run w.reverse p.1 p.2 = X.run w.inv p.1 p.2 := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons i w ih =>
    obtain ⟨⟨hi,h₀⟩,hw⟩ := Word.based_cons.mp h
    have ha : AnalyticAt ℝ (fun p : E × State => (i.2 p.1,X.run (Word.inv w) p.1 p.2)) 0 :=
      (hi.comp_of_eq (analytic_fst (0:E × State)) rfl).prod (X.run_analytic hw.inv)
    have ht := ha.continuousAt.tendsto
    rw [show (i.2 (0:E × State).1,X.run (Word.inv w) (0:E × State).1 (0:E × State).2) = 0 from
      Prod.ext h₀ (X.run_zero hw.inv)] at ht
    filter_upwards [ih hw,ht.eventually (X.opposite_evolve (corner_cube i.1))] with p hp he
    rw [List.reverse_cons,Word.inv_cons,run_append,run_append,hp]
    exact he

end System

lemma Word.Arc.reverse {w : Word m ℝ} (h : w.Arc) : Arc w.reverse :=
  ⟨fun _ hi => h.based _ (List.mem_reverse.mp hi),
    h.positive.mono fun _ hp _ hi => hp _ (List.mem_reverse.mp hi)⟩

namespace System

theorem AtOrder.opposite (h : X.AtOrder k v) : X.opposite.AtOrder k (-v) := by
  obtain ⟨w,hw,hl⟩ := h
  refine ⟨w.reverse,hw.reverse,?_⟩
  have hd := run_difference (X := X) (a := fun s => X.run w s 0) (b := fun _ => 0)
    hw.based.inv (X.run0_analytic hw.based) analyticAt_const (X.run_zero hw.based)
    rfl (by simpa using hl : Leading k _ v)
  have ht : Tendsto (fun s : ℝ => (s,(0:State))) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun s : ℝ => (s,(0:State))) 0 by fun_prop).tendsto
  apply hd.neg.congr
  filter_upwards [ht.eventually (X.run_inverse hw.based),
    ht.eventually (X.opposite_run hw.based)] with s hs he
  simpa using (congrArg (fun z => -(z-X.run w.inv s 0)) hs).trans (by simpa using he.symm)

theorem WordCone.opposite (h : X.WordCone v) : X.opposite.WordCone (-v) := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,hh.opposite⟩

end System

lemma System.opposite_wordCone (X : System m) (v : State) :
    X.opposite.WordCone v ↔ X.WordCone (-v) := by
  constructor
  · intro h
    simpa only [opposite_opposite] using h.opposite
  intro h
  simpa only [neg_neg] using h.opposite

lemma Frame.Oriented.flip {F : Frame} (h : F.Oriented X) : F.flip.Oriented X.opposite := by
  constructor
  · intro v
    rw [flip_Z,neg_eq_zero,← h.plane]
    change (X.opposite.WordCone v ∧ X.opposite.WordCone (-v)) ↔
      X.WordCone v ∧ X.WordCone (-v)
    rw [System.opposite_wordCone,System.opposite_wordCone,neg_neg,and_comm]
  have hh : F.flip.point 0 1 = -F.point 0 1 := by
    rw [flip_point,point,point,← map_neg]
    simp
  rw [hh]
  exact h.up.opposite

end STLC3
