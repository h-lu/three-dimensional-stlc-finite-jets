/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
open RayHeight

variable {f g u : ℝ → ℝ}

/-- A positive definable parameter tending to zero. -/
structure Zoom (f : ℝ → ℝ) : Prop where
  known : one.known f
  tends : Tendsto f (𝓝[>] 0) (𝓝[>] 0)

lemma zoom_iff (hf : one.known f) (ht : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x) : Zoom f :=
  ⟨hf,tendsto_nhdsWithin_iff.mpr ⟨ht,hp⟩⟩

namespace Zoom

lemma small (h : Zoom f) : Tendsto f (𝓝[>] 0) (𝓝 0) :=
  h.tends.mono_right nhdsWithin_le_nhds

lemma pos (h : Zoom f) : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x :=
  h.tends.eventually self_mem_nhdsWithin

lemma pull (h : Zoom f) (hg : one.known g) : one.known (fun x => g (f x)) := by
  obtain ⟨u,hu,he⟩ := one_model hg
  exact one.congr (hu one (one.tuple_scalar h.known)).scalar (h.tends.eventually he.symm)

lemma pull_tuple (h : Zoom f) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : one.Tuple g) : one.Tuple (fun x => g (f x)) :=
  fun L => h.pull (hg L)

lemma comp (hg : Zoom g) (h : Zoom f) : Zoom (fun x => g (f x)) :=
  ⟨h.pull hg.known,hg.tends.comp h.tends⟩

lemma right_inverse (h : Zoom f) : ∃ g, Zoom g ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), f (g r) = r := by
  obtain ⟨k,hk,hk'⟩ := System.Study.floor_power h.known h.pos h.small
  obtain ⟨u,hu,he⟩ := one_model h.known
  have p := Func.fst (E := ℝ) (F := ℝ)
  have q := Func.snd (E := ℝ) (F := ℝ)
  have hr := (((Func.const 0).lt q).and (((q.pow k).le p).and ((hu.comp q).eq p)))
  have hf : ∃ᶠ r in 𝓝[>] (0:ℝ), ∃ x : ℝ, 0 < x ∧ x^k ≤ r ∧ u x = r := by
    intro hg
    obtain ⟨r,ha,hb,hc,hd⟩ := ((h.tends.eventually hg).and
      (hk'.and (he.and eventually_mem_nhdsWithin))).exists
    exact ha ⟨r,hd,hb,hc.symm⟩
  obtain ⟨g,hg,hg'⟩ := hr.select regular.point hf
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < g r := hg'.mono fun _ h => h.1
  have ht : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hg',hp,Ioo_mem_nhdsGT (pow_pos hε k)] with r hr hp he
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
    exact lt_of_pow_lt_pow_left₀ k hε.le (hr.2.1.trans_lt he.2)
  have hz := zoom_iff hg.scalar ht hp
  refine ⟨g,hz,?_⟩
  filter_upwards [hg',hz.tends.eventually he] with r hr he
  exact he.trans hr.2.2

lemma covers (h : Zoom f) {P : ℝ → Prop} (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), P (f r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
  obtain ⟨g,hg,he⟩ := h.right_inverse
  filter_upwards [hg.tends.eventually hp,he] with r hr he
  simpa only [he] using hr

end Zoom
end Tame.Radius
end STLC3
