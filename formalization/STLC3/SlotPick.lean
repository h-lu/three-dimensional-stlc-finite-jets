/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotStrip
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

def window (z : ℝ × ℝ) : Prop := 0 < z.1 ∧ z.2 ∈ Icc 0 (f.dur z.1 j)

lemma window_test : FiniteTest (f.window j) :=
  (FiniteTest.lt analyticAt_const (analytic_fst _)).and
    ((FiniteTest.le analyticAt_const (analytic_snd _)).and
      (FiniteTest.le (analytic_snd _)
        ((component f.dur_analytic j).comp_of_eq (analytic_fst _) rfl)))

lemma shrink {p : ℝ × ℝ → Prop} (h : ∀ᶠ z in 𝓝 0, f.window j z → p z) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j), p (s,r) := by
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp h
  have ht := (component f.dur_analytic j).continuousAt.tendsto
  rw [f.dur_zero,Pi.zero_apply] at ht
  filter_upwards [self_mem_nhdsWithin,(ht.eventually_lt_const hd).filter_mono
    nhdsWithin_le_nhds,(eventually_mem_set.mpr (ball_mem_nhds (0:ℝ) hd)).filter_mono
      nhdsWithin_le_nhds] with s hp hs hu r hr
  refine hh (show (s,r) ∈ ball (0:ℝ × ℝ) d from ?_) ⟨hp,hr⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hu,?_⟩
  simpa only [Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_nonneg hr.1] using hr.2.trans_lt hs

structure Pick where
  path : ℝ → ℝ × ℝ
  analytic : AnalyticAt ℝ path 0
  zero : path 0 = 0
  inside : ∀ᶠ s in 𝓝[>] (0:ℝ), f.window j (path s)

variable {f j}
namespace Pick
variable (a : f.Pick j)

def visit : f.Visit :=
  Visit.choose f j (g := fun s => (a.path s).1) (u := fun s => (a.path s).2)
    ((analytic_fst _).comp a.analytic) (congrArg Prod.fst a.zero)
    (a.inside.mono fun _ h => h.1) ((analytic_snd _).comp a.analytic)
    (congrArg Prod.snd a.zero) (a.inside.mono fun _ h => h.2)

lemma slot : a.visit.AtSlot j := a.visit.at_index
lemma eq : a.visit.q = f.strip j ∘ a.path := rfl

lemma limit : Tendsto a.path (𝓝[>] 0) (𝓝 0) := by
  simpa only [a.zero] using a.analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

lemma positive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (radial a.path s).1 := by
  obtain ⟨k,hk,hh⟩ := radial_ratio a.visit.analytic a.visit.zero a.visit.pos
  have ht := radial_map (ContinuousLinearMap.fst ℝ ℝ ℝ) a.analytic
  filter_upwards [a.visit.pos,hh.eventually_const_lt (by positivity : 0 < (k:ℝ)),
    ht.filter_mono nhdsWithin_le_nhds] with s hs he hu
  have h : 0 < radial a.visit.base s := (div_pos_iff_of_pos_right hs).mp he
  change radial a.visit.base s = (radial a.path s).1 at hu
  rwa [← hu]

end Pick

/-- A failure anywhere in a shrinking slot can be followed analytically,
including at either endpoint. -/
theorem check_slot {p : ℝ × ℝ → Prop} (ht : FiniteTest p)
    (h : ∀ a : f.Pick j, ∀ᶠ s in 𝓝[>] (0:ℝ), p (a.path s)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j), p (s,r) := by
  apply shrink f j
  by_contra! he
  obtain ⟨g,hg,hz,hh⟩ := ((f.window_test j).and ht.neg).arc he
  let a : f.Pick j := ⟨g,hg,hz,hh.mono fun _ ha => ha.1⟩
  obtain ⟨s,hs,ht'⟩ := (hh.and (h a)).exists
  exact hs.2 ht'

end Hierarchy.Family
end STLC3
