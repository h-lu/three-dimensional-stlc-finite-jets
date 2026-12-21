/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraNorm
public import STLC3.MeasurableChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ × E → Prop} {R : (ℝ × E) × ℝ → Prop}

open STLC3.Scale
variable {a b : ℝ × E → ℝ} {Q : ℝ × E → Prop}

/-- A property verified on every definable choice holds on the full
fibre for all sufficiently small parameters. -/
lemma Rel.on_fibres (hp : Rel P) (hq : Rel Q)
    (h : ∀ f : ℝ → E, one.Tuple f → (∀ᶠ s in 𝓝[>] (0:ℝ), P (s,f s)) →
      ∀ᶠ s in tiny, Q (s,f s)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, P (s,x) → Q (s,x) := by
  by_contra hn
  have he := not_eventually.mp hn
  simp only [not_forall] at he
  obtain ⟨f,hf,hh⟩ := (hp.and hq.neg).select regular.point
    (he.mono fun _ ⟨y,hy,hn⟩ => ⟨y,hy,hn⟩)
  obtain ⟨_,ht,ht'⟩ := ((h f hf (hh.mono fun _ g => g.1)).and (hh.filter_mono tiny_le)).exists
  exact ht'.2 ht

lemma Func.uniform_bound (ha : Func a) (hb : Func b) (hp : Rel P)
    (h : ∀ f : ℝ → E, one.Tuple f → (∀ᶠ s in 𝓝[>] (0:ℝ), P (s,f s)) →
      along tiny (fun s => a (s,f s)) ≲ₐ along tiny (fun s => b (s,f s))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, P (s,x) → |a (s,x)| ≤ C*|b (s,x)| := by
  have hr : Rel (fun z : (ℝ × E) × ℝ => |a z.1| ≤ z.2*|b z.1|) :=
    (ha.abs.comp Func.fst).le (Func.snd.mul (hb.abs.comp Func.fst))
  apply uniform_choice hp hr
  · exact Eventually.of_forall fun _ _ _ _ _ _ hab hh =>
      hh.trans (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
  intro f hf hh
  obtain ⟨n,hn⟩ := dominated_iff.mp (h f hf hh)
  refine ⟨max 1 n,le_max_left _ _,?_⟩
  exact hn.mono fun _ g => g.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

lemma Func.uniform_small (ha : Func a) (hb : Func b) (hp : Rel P)
    (h : ∀ f : ℝ → E, one.Tuple f → (∀ᶠ s in 𝓝[>] (0:ℝ), P (s,f s)) →
      along tiny (fun s => a (s,f s)) ≪ₐ along tiny (fun s => b (s,f s))) (n : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, P (s,x) → (n:ℝ)*|a (s,x)| ≤ |b (s,x)| :=
  hp.on_fibres (((Func.const (n:ℝ)).mul ha.abs).le hb.abs)
    fun f hf hh => faint_iff.mp (h f hf hh) n

end Tame
end STLC3
