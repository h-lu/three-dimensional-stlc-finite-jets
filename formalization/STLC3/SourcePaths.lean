/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SourceLists

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
variable {m n : ℕ} {X : System m}

lemma Tame.Fibres.iUnion {ι : Type} [Finite ι] {S : ι → ℝ → Set State}
    (h : ∀ i, Fibres (S i)) : Fibres (fun t => ⋃ i, S i t) := by
  choose P hp he using h
  refine ⟨_,Rel.some hp,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht x
  rw [mem_iUnion]
  exact exists_congr fun i => ht i x

lemma slot_compact (j : Fin n → Label m) (t : ℝ) :
    IsCompact {v | slotTest j (t,v)} := by
  apply (isCompact_closedBall 0 t).of_isClosed_subset
  · have he : {v | slotTest j (t,v)} =
        (⋂ i : Fin n, {v : Fin n → ℝ | 0 ≤ v i}) ∩ {v | ∑ i, v i ≤ t} := by
      ext v
      simp [slotTest,Word.Positive,slots,List.mem_ofFn,Word.time,List.map_ofFn,List.sum_ofFn]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  exact (slots_norm hv.1).trans hv.2

namespace System

theorem Sources.origin (X : System m) : X.Sources (fun _ => {0}) := by
  refine ⟨⟨_,(Func.snd (E := ℝ) (F := State)).eq (Func.const 0),
    Eventually.of_forall fun _ _ => Iff.rfl⟩,1,one_pos,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [one_mul,singleton_subset_iff]
  exact X.zero_reachable (le_of_lt ht)

def fixedPath (X : System m) (j : Fin n → Label m) (t : ℝ) : Set State :=
  (fun v => X.run (slots j) v 0) '' {v | slotTest j (t,v)}

lemma fixedPath_tame (X : System m) (j : Fin n → Label m) : Fibres (X.fixedPath j) := by
  have he : X.fixedPath j =
      Front.image (fun _ => {0}) (slotTest j) (fun z => X.run (slots j) z.1 z.2) := by
    funext t
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(v,0),rfl,hv,rfl⟩
    rintro ⟨⟨v,a⟩,ha,hv,rfl⟩
    change a = 0 at ha
    subst a
    exact ⟨v,hv,rfl⟩
  rw [he]
  exact (((Sources.origin X).front 0 0).word j).tame

lemma fixedPath_compact (X : System m) (j : Fin n → Label m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (X.fixedPath j t) := by
  have ha : AnalyticAt ℝ (fun v => X.run (slots j) v 0) 0 :=
    (X.run_analytic (slots_based j)).comp (f := fun v => (v,(0:State)))
      (analyticAt_id.prod analyticAt_const)
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  apply (slot_compact j t).image_of_continuousOn
  exact fun v hv => (he v (by
    rw [mem_ball,dist_zero_right]
    exact ((slots_norm hv.1).trans hv.2).trans_lt ht.2)).continuousAt.continuousWithinAt

/-- All corners and all schedules of bounded length, including the empty word. -/
def paths (X : System m) (N : ℕ) (t : ℝ) : Set State :=
  {x | ∃ w : Schedule m, w.length ≤ N ∧ w.Positive () ∧ w.time () ≤ t ∧ X.run w () 0 = x}

theorem paths_eq (X : System m) (N : ℕ) :
    X.paths N = fun t => ⋃ n : Fin (N+1), ⋃ j : Fin n.val → Label m, X.fixedPath j t := by
  funext t
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨w,hw,hp,ht,rfl⟩
    obtain ⟨i,v,he⟩ := slots_rep w
    refine ⟨⟨w.length,Nat.lt_succ_of_le hw⟩,i,v,?_,?_⟩
    · rw [← he,Word.positive_pull] at hp
      rw [← he,Word.time_pull] at ht
      exact ⟨hp,ht⟩
    conv => rhs; rw [← he,System.run_pull]
  rintro ⟨n,j,v,hv,rfl⟩
  refine ⟨(slots j).pull (fun _ => v),?_,Word.positive_pull.mpr hv.1,?_,?_⟩
  · simpa [Word.pull,slots] using Nat.le_of_lt_succ n.isLt
  · rw [Word.time_pull]; exact hv.2
  rw [System.run_pull]

theorem paths_sources (X : System m) (N : ℕ) : X.Sources (X.paths N) := by
  obtain ⟨δ,hδ,he⟩ := X.run_reachable (E := Unit)
  refine ⟨?_,1,one_pos,?_⟩
  · rw [paths_eq]
    exact Fibres.iUnion (fun n => Fibres.iUnion (fun j => X.fixedPath_tame j))
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rintro _ ⟨w,_,hp,hw,rfl⟩
  rw [one_mul]
  exact X.reachable_mono hw (he hp (hw.trans ht.2.le))

theorem paths_initial (X : System m) (N : ℕ) : Initial (X.paths N) := by
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (X.paths N t) := by
    rw [paths_eq]
    filter_upwards [eventually_all.mpr fun n : Fin (N+1) =>
      eventually_all.mpr fun j : Fin n.val → Label m => X.fixedPath_compact j] with t ht
    exact isCompact_iUnion fun n => isCompact_iUnion (ht n)
  filter_upwards [hc,self_mem_nhdsWithin] with t ht hp
  exact ⟨ht,[],Nat.zero_le N,by simp [Word.Positive],le_of_lt hp,rfl⟩

end System
end STLC3
