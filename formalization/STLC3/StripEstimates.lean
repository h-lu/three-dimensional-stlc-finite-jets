/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation STLC3.Scale
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℝ × ℝ → E} {a b : ℝ × ℝ → ℝ}

namespace OnStrip

lemma interval : Rel (fun z : ℝ × ℝ => z.2 ∈ Icc (0:ℝ) 1) :=
  ((Func.const _).le Func.snd).and (Func.snd.le (Func.const _))

lemma bound (ha : OnStrip a) (hb : OnStrip b)
    (h : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
      along tiny (fun s => a (s,u s)) ≲ₐ along tiny (fun s => b (s,u s))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      |a (s,u)| ≤ C*|b (s,u)| := by
  obtain ⟨p,hp,he⟩ := ha
  obtain ⟨q,hq,hf⟩ := hb
  obtain ⟨C,hc,hh⟩ := hp.uniform_bound hq interval (by
    intro u hu hv
    have hx := along_eq.mpr (he.selected hv)
    have hy := along_eq.mpr (hf.selected hv)
    rw [← hx,← hy]
    exact h u hu.scalar hv)
  refine ⟨C,hc,?_⟩
  filter_upwards [he.point,hf.point,hh] with s hs ht hk u hu
  rw [hs u hu,ht u hu]
  exact hk u hu

lemma positive (ha : OnStrip a)
    (h : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
      0 < along tiny (fun s => a (s,u s))) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, 0 < a (s,u) := by
  obtain ⟨p,hp,he⟩ := ha
  have hh := interval.on_fibres ((Func.const 0).lt hp) (by
    intro u hu hv
    exact ((along_pos.mp (h u hu.scalar hv)).and (he.selected hv)).mono
      fun _ g => lt_of_lt_of_eq g.1 g.2)
  filter_upwards [he.point,hh] with s hs ht u hu
  rw [hs u hu]
  exact ht u hu

lemma selected {u : ℝ → ℝ} (h : OnStrip f) (hu : one.known u)
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) :
    one.Tuple (fun s => f (s,u s)) := by
  obtain ⟨g,hg,he⟩ := h
  apply (hg one (regular.point.prod (one.tuple_scalar hu))).congr
  exact (he.point.and hv).mono fun _ hy => (hy.1 _ hy.2).symm

end OnStrip
end Tame
end STLC3
