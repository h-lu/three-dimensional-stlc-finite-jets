/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CriticalPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι : Type} {u : Ultrafilter α}

lemma tower_near : (tower tiny tiny : Filter (ℝ × ℝ)) ≤ Radius.near (𝓝[>] 0) := by
  intro S hS
  apply tower_iff.mpr
  exact ((eventually_curry_iff.mp (eventually_mem_set.mpr hS)).filter_mono tiny_le).mono
    fun _ h => h.filter_mono tiny_le

lemma around_time {T : ℝ} :
    Tendsto (fun z : ℝ × ℝ => (T+z.2,z.1)) (box tiny ℝ) (𝓝 (T,0)) := by
  have h : Tendsto (@Prod.snd ℝ ℝ) (box tiny ℝ) (𝓝 0) := tendsto_snd
  have hh := (h.const_add T).prodMk_nhds (tiny_limit.comp tendsto_fst)
  rwa [add_zero] at hh

lemma untouched {Q : ℝ × ℝ → Prop} (h : Rel Q)
    (he : ∀ᶠ z in tower tiny tiny, Q z) :
    ∀ᶠ T in tiny, ∀ᶠ z in box tiny ℝ, Q (T+z.2,z.1) := by
  have hx := (Radius.param Radius.regular.point).prod
    ((Radius.field Radius.one).tuple_scalar (Radius.radius Radius.one))
  obtain ⟨b,hb⟩ := h (Radius.field Radius.one) hx
  obtain ⟨_,hp,hq⟩ := (he.and (hb.filter_mono tower_near)).exists
  have ht : ∀ᶠ z in Radius.near (𝓝[>] (0:ℝ)), Q z := hb.mono fun _ hh => hh.mpr (hq.mp hp)
  have hu := Radius.regular.joint h Radius.regular.point (eventually_curry_iff.mp ht)
  filter_upwards [hu.filter_mono tiny_le] with T hT
  filter_upwards [around_time.eventually hT,tendsto_fst.eventually tiny_pos] with z hz hp
  exact hz hp

/-- A choice from a finite family that works for a generic point
works throughout a neighbourhood, after the centre is chosen. -/
lemma fixed_branch [Finite ι] {P : ι → α → ℝ × ℝ → Prop} (h : ∀ i a, Rel (P i a))
    (he : ∀ᶠ a in u, ∀ᶠ z in tower tiny tiny, ∃ i, P i a z) :
    ∃ i, OnCurves (Centres u) tiny (fun z => P i z.1.1.1 (z.1.1.2+z.2,z.1.2)) := by
  have hh : ∀ᶠ a in u, ∃ i, ∀ᶠ z in tower tiny tiny, P i a z :=
    he.mono fun _ ha => Ultrafilter.eventually_exists_iff.mp ha
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨i,tower_iff.mpr (hi.mono fun a ha => untouched (h i a) ha)⟩

end Tame.Preparation
end STLC3
