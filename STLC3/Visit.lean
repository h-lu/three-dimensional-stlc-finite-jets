/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

/-- An analytic parametrisation of a point in the word, with the unused
part of the cutting slot left in the suffix. -/
structure Visit where
  base : ℝ → ℝ
  analytic : AnalyticAt ℝ base 0
  zero : base 0 = 0
  pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < base s
  index : Fin n
  pre : ℝ → Times n
  regular : AnalyticAt ℝ pre 0
  init : pre 0 = 0
  chosen : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ pre s ∧ pre s ≤ f.dur (base s) ∧
    Divided index (pre s) (f.dur (base s) - pre s)

variable {f}
namespace Visit
variable (w : f.Visit)

def post (s : ℝ) := f.dur (w.base s) - w.pre s
def q (s : ℝ) := endpoint i X (f.start (w.base s)) (w.pre s)
def up (s : ℝ) := plan i (f.coeffs (w.base s)) (w.pre s)
def down (s : ℝ) := plan i (f.coeffs (w.base s)) (w.post s)

lemma right : Tendsto w.base (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa only [w.zero] using w.analytic.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)),w.pos⟩

lemma post_analytic : AnalyticAt ℝ w.post 0 :=
  (f.dur_analytic.comp_of_eq w.analytic w.zero).sub w.regular

lemma post_zero : w.post 0 = 0 := by simp [post,w.zero,w.init,f.dur_zero]

lemma start_analytic : AnalyticAt ℝ (fun s => f.start (w.base s)) 0 :=
  f.start_analytic.comp_of_eq w.analytic w.zero

lemma start_zero : f.start (w.base 0) = 0 := by rw [w.zero,f.start_zero]

lemma q_analytic : AnalyticAt ℝ w.q 0 :=
  (flow_analytic i X).comp_of_eq (w.regular.prod w.start_analytic)
    (Prod.ext w.init w.start_zero)

lemma q_zero : w.q 0 = 0 := by
  rw [q,w.start_zero,w.init]
  exact flow_zero i X

lemma full (s : ℝ) : w.pre s + w.post s = f.dur (w.base s) := add_sub_cancel _ _

lemma split_limit : Tendsto (fun s => (w.pre s,w.post s,f.start (w.base s))) (𝓝 0) (𝓝 0) := by
  have h := w.regular.prod (w.post_analytic.prod w.start_analytic)
  simpa only [w.init,w.post_zero,w.start_zero,Prod.zero_eq_mk] using h.continuousAt.tendsto

lemma slice :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (f.priced (w.base s)).Slice X (f.start (w.base s)) (w.up s) (w.down s) := by
  filter_upwards [w.chosen,(w.split_limit.eventually (divided_flow i X w.index)).filter_mono
    nhdsWithin_le_nhds] with s hs he
  have hp : 0 ≤ w.post s := sub_nonneg.mpr hs.2.1
  have hh := slice_of_endpoint hs.1 hp (he hs.2.2) (f.coeffs (w.base s))
  rw [w.full] at hh
  exact hh

lemma up_eq (s : ℝ) : (w.up s).finish X (f.start (w.base s)) = w.q s := Times.finish

lemma down_eq :
    ∀ᶠ s in 𝓝[>] (0:ℝ), endpoint i X (w.q s) (w.post s) = f.stop (w.base s) := by
  filter_upwards [w.slice] with s hs
  simpa only [up_eq,down,Times.finish,priced,stop] using hs.finish

lemma speed_bound :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ j, 0 ≤ w.pre s j ∧ w.pre s j ≤ 2 * radial w.pre s j ∧ 0 ≤ radial w.pre s j ∧
        radial w.pre s j ≤ C * w.pre s j := by
  apply radial_bounds_all w.regular w.init
  intro j
  rcases (component w.regular j).eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact Or.inl (h.filter_mono nhdsWithin_le_nhds)
  right
  filter_upwards [w.chosen,h.filter_mono (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun x hx => ne_of_gt hx))] with s hs he
  exact lt_of_le_of_ne (hs.1 j) he.symm

lemma active : ∀ᶠ s in 𝓝[>] (0:ℝ), Active (f.dur (w.base s)) (radial w.pre s) := by
  obtain ⟨C,hC,hb⟩ := w.speed_bound
  filter_upwards [hb,w.chosen] with s hs hc j hj
  obtain ⟨h₀,_,hl,hu⟩ := hs j
  have h : w.pre s j = 0 := le_antisymm ((hc.2.1 j).trans_eq hj) h₀
  rw [h,mul_zero] at hu
  exact le_antisymm hu hl

end Visit
end Hierarchy.Family
end STLC3
