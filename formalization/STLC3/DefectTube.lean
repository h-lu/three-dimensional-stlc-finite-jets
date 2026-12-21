/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

/-- The negation of existence of a bounded solution germ. -/
structure Missing (A : ℝ × ℝ → ℝ) : Prop extends Law A where
  missing : NoRoot A

def tube (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {y | |y-f s| ≤ 8 * |defect A f s|}

lemma center_mem (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (s : ℝ) : f s ∈ tube A f s := by
  show |f s-f s| ≤ _
  rw [sub_self,abs_zero]; positivity

namespace Missing
variable (H : Missing A)

include H in
lemma smaller (hf : FiniteGerm f) :
    ∃ g, FiniteGerm g ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), 4 * |defect A g s| ≤ |defect A f s| := by
  obtain ⟨y,_,ht⟩ := H.toLaw.improve hf (H.missing hf)
  have hh := ht.abs
  rw [abs_zero] at hh
  refine ⟨_,H.toLaw.finite_shift hf y,?_⟩
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ) < 1/4),H.missing hf] with s hs hn
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hn)] at hs
  linarith

include H in
lemma nested (hf : FiniteGerm f) (hg : FiniteGerm g)
    (hh : ∀ᶠ s in 𝓝[>] (0:ℝ), 4 * |defect A g s| ≤ |defect A f s|) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), tube A g s ⊆ tube A f s := by
  filter_upwards [hh,H.toLaw.compare hg hf] with s hs he v hv
  change |v-g s| ≤ 8 * |defect A g s| at hv
  change |v-f s| ≤ _
  linarith only [hs,hv,abs_sub_le v (g s) (f s),he,
    abs_sub (defect A g s) (defect A f s),abs_nonneg (defect A f s)]

include H in
lemma intersect (hf : FiniteGerm f) (hg : FiniteGerm g) :
    ∃ h, FiniteGerm h ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), tube A h s ⊆ tube A f s ∩ tube A g s := by
  rcases one.dichotomy (one.abs (H.toLaw.residual hf).known)
    (one.abs (H.toLaw.residual hg).known) with h|h
  · obtain ⟨a,ha,he⟩ := H.smaller hf
    have hh := H.nested hg ha (he.and h |>.mono fun _ hx => hx.1.trans hx.2)
    exact ⟨a,ha,((H.nested hf ha he).and hh).mono fun _ hx => subset_inter hx.1 hx.2⟩
  obtain ⟨a,ha,he⟩ := H.smaller hg
  have hh := H.nested hf ha (he.and h |>.mono fun _ hx => hx.1.trans hx.2.le)
  exact ⟨a,ha,(hh.and (H.nested hg ha he)).mono fun _ hx => subset_inter hx.1 hx.2⟩

/-- A set is large when it contains the entire residual tube of some
bounded germ. Intersections use a strict improvement of the smaller
of the two residuals. -/
def band (H : Missing A) : Filter (ℝ × ℝ) where
  sets := {s | ∃ f, FiniteGerm f ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ tube A f t, (t,y) ∈ s}
  univ_sets := ⟨_,FiniteGerm.const 0,Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨f,hf,h⟩ hst
    exact ⟨f,hf,h.mono fun _ he y hy => hst (he y hy)⟩
  inter_sets := by
    rintro s t ⟨f,hf,h⟩ ⟨g,hg,h'⟩
    obtain ⟨a,ha,he⟩ := H.intersect hf hg
    refine ⟨a,ha,?_⟩
    filter_upwards [he,h,h'] with r hr hs ht y hy
    exact ⟨hs y (hr hy).1,ht y (hr hy).2⟩

instance proper (H : Missing A) : NeBot H.band := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in H.band, False := by rw [h]; simp
  obtain ⟨f,_,hf⟩ := he
  obtain ⟨t,ht⟩ := hf.exists
  exact ht _ (center_mem A f t)

lemma fst : Tendsto Prod.fst H.band (𝓝[>] 0) := by
  intro s hs
  exact ⟨_,FiniteGerm.const 0,(show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ s from hs).mono
    fun _ ht _ _ => ht⟩

lemma mem (hf : FiniteGerm f) : ∀ᶠ z in H.band, z.2 ∈ tube A f z.1 :=
  ⟨f,hf,Eventually.of_forall fun _ _ h => h⟩

def over (H : Missing A) := one.pull H.fst

end Missing
end Singular
end STLC3
