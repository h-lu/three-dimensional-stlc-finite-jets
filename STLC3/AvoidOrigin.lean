/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Protected
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {x : Plane} {s r : State × ℝ} {l δ : ℝ} {w u v : Plan m} {a c : State}
    {B : X.Region}

variable {U : Set State} {α : ℝ}

lemma Plan.Positive.idle_of_zero (hw : w.Positive) (ht : w.time = 0) : w.Idle := by
  induction w with
  | nil => exact idle_nil
  | cons i w ih =>
    obtain ⟨hi,hw⟩ := pos_cons.mp hw
    rw [time_cons] at ht
    obtain ⟨he,he'⟩ := (add_eq_zero_iff_of_nonneg hi hw.time_nonneg).mp ht
    exact idle_cons.mpr ⟨he,ih hw he'⟩

namespace PriceData

theorem Optimal.start_ne_zero (h : D.Optimal F b l x s w) (hl : 0 < l)
    (hs : F.restartRate b D.B*w.time < 1) (hn : ¬ w.Idle)
    (ha : X.paths 1 D.T ×ˢ {0} ⊆ D.S) : s.1 ≠ 0 := by
  intro he
  obtain ⟨p,q,i,t,rfl,hp,ht⟩ := h.pos.first_live hn
  let u : Plan m := p ++ [(i,t)]
  have hh : p ++ (i,t) :: q = u ++ q := (List.append_assoc p [(i,t)] q).symm
  rw [hh] at h hs
  have g := Plan.Slice.boundary h.fits
  have hu : t ≤ u.time := by
    rw [show u = p ++ [(i,t)] from rfl,Plan.time_append,Plan.time_cons,Plan.time_nil,add_zero]
    exact le_add_of_nonneg_left h.fits.first.first.pos.time_nonneg
  have hz : u.finish X s.1 ∈ X.paths 1 D.T := by
    refine ⟨[(i.1,fun _ => t)],le_rfl,by simp [Word.Positive,ht.le],
      by simpa using hu.trans (g.time_le.trans h.time),?_⟩
    unfold u
    rw [Plan.finish_append,hp.finish D.chart h.fits.start,he]
    rfl
  have hr : (u.finish X s.1,0) ∈ D.S := ha ⟨hz,rfl⟩
  exact (lt_irrefl _) (h.no_contact g hr hl hs (ht.trans_le hu) rfl)

theorem Protected.zero_start (h : D.Protected F α U) (hw : D.Optimal F b l x s w)
    (hl : 0 ≤ l) (hs : Optimal.Light D F b w) (ho : 0 ∈ U) (he : F.P s.1 = 0) :
    s.1 = 0 := by
  have hh := h.start hw.source ho
  simp only [Frame.gain,he,map_zero,sub_zero,norm_zero,mul_zero,zero_sub] at hh
  have hw' : D.Optimal F b l x s (([] : Plan m) ++ w) := hw
  have g := Plan.Slice.boundary hw'.fits
  have he' := hw'.raised g D.origin hl hs (y := 0) (by simp)
  simp only [Plan.finish_nil,Prod.fst_zero,map_zero,he,sub_zero,norm_zero,mul_zero,add_zero] at he'
  have hz : F.Z s.1 = 0 := by linarith
  apply F.injective
  rw [map_zero]
  exact Prod.ext he hz

theorem Protected.off_origin (h : D.Protected F α U) (hw : D.Optimal F b l x s w)
    (hl : 0 < l) (hs : Optimal.Light D F b w) (ho : 0 ∈ U)
    (hn : ¬ w.Idle) (ha : X.paths 1 D.T ×ˢ {0} ⊆ D.S)
    (g : w.Slice X s.1 u v) : F.P (u.finish X s.1) ≠ 0 := by
  rcases g.before.time_nonneg.eq_or_lt with ht|ht
  · rw [(g.before.idle_of_zero ht.symm).finish D.chart hw.fits.start]
    exact fun he => hw.start_ne_zero hl hs.1 hn ha (h.zero_start hw hl.le hs ho he)
  exact (show F.P (u.finish X s.1) ≠ F.P 0 from h.avoid hw g hl hs.1 ht D.origin ho)
    ∘ (fun he => he.trans (map_zero F.P).symm)

end PriceData

lemma Positions.Stopped.nonidle {n : ℕ} {I : List (Label m)} (h : Stopped n I w)
    (hn : 0 < n) : ¬ w.Idle := by
  have he : cycles n I ≠ [] := by
    cases n with
    | zero => omega
    | succ k =>
      rw [cycles_succ]
      intro hh
      have hi := (List.append_eq_nil_iff.mp hh).1
      have hs := h.size
      rw [hi] at hs
      simp at hs
  obtain ⟨a,L,hL⟩ := List.exists_cons_of_ne_nil he
  obtain ⟨p,u,v,ρ,t,rfl,_,_,_,_,ht⟩ := h.mark [] a L hL
  intro hi
  have ht' := hi ((a,ρ),t) (by simp)
  exact ht.ne' ht'
end STLC3
