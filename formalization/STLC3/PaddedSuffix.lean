/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PaddedFlow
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


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

def splice (f : Family B D F i X univ K) (x z : Fin n) (s : ℝ) (u : Times n) :=
  (Visit.after f x).pre s + u + Times.last z.val (f.dur s)

lemma splice_id (f : Family B D F i X univ K) (he : x < z) (s : ℝ) :
    f.splice x z s (inside x z (f.dur s)) = f.dur s := by
  ext k
  simp only [splice,Pi.add_apply,Visit.after_pre,inside,mem_Ioo,Times.last,← Fin.le_def]
  split_ifs <;> first | omega | simp

lemma splice_flow {ι : Type} {l : Filter ι} {g : ι → ℝ} {u : ι → Times n}
    (f : Family B D F i X univ K) (he : x < z) (hg : Tendsto g l (𝓝 0))
    (hu : Tendsto u l (𝓝 0)) :
    ∀ᶠ p in l, (∀ k, k < x → u p k = 0) → (∀ k, z < k → u p k = 0) →
      endpoint i X (f.start (g p)) (f.splice x z (g p) (u p)) =
        f.suffix (g p) z.val (endpoint i X ((Visit.after f x).q (g p)) (u p)) := by
  have hp : Tendsto (fun p => (Visit.after f x).pre (g p)) l (𝓝 0) :=
    (Visit.after f x).pre_limit.fst_nhds.comp hg
  have hs : Tendsto (fun p => f.start (g p)) l (𝓝 0) := by
    have hh := f.start_analytic.continuousAt.tendsto
    rw [f.start_zero] at hh
    exact hh.comp hg
  have hv : Tendsto (fun p => Times.last z.val (f.dur (g p))) l (𝓝 0) :=
    (last_limit f.dur_analytic f.dur_zero z.val).snd_nhds.comp hg
  have hw := hp.add hu
  rw [zero_add] at hw
  filter_upwards [(hp.prodMk_nhds (hu.prodMk_nhds hs)).eventually (divided_flow i X x),
    (hw.prodMk_nhds (hv.prodMk_nhds hs)).eventually (divided_flow i X z)] with p h₁ h₂ hl hr
  rw [splice,← h₂,← h₁]
  · rfl
  · exact ⟨fun k hk => by simp [Visit.after_pre,hk.not_ge],hl⟩
  exact ⟨fun k hk => by simp [Visit.after_pre,(he.trans hk).not_ge,hr k hk],
    fun k hk => by simp [Times.last,hk.not_ge]⟩

lemma splice_charge (f : Family B D F i X univ K) (he : x < z) (s a b : ℝ) (u : Times n) :
    charge (f.toll s) (f.splice x z s (padded x z a u b)) - charge (f.toll s) (f.dur s) =
    f.toll s x*a+(charge (f.toll s) u-charge (f.toll s) (inside x z (f.dur s)))+f.toll s z*b := by
  conv_lhs => rhs; rw [← f.splice_id he s]
  simp only [splice,padded,add_charge,one_charge]
  ring

end Hierarchy.Family

end STLC3
