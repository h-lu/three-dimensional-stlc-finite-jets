/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {t f g h : ι → ℝ}
    {B M N A C L K δ ε : ℝ} {u v w : ι} {d i k : ℕ} {Z : ℕ → ι → ℝ}

def size (Z : ℕ → ι → ℝ) (d : ℕ) := sInf {N | 0 ≤ N ∧ Bound Z d N}

omit [LinearOrder ι] in
lemma Bound.size_le (h : Bound Z d N) (hn : 0 ≤ N) : size Z d ≤ N :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨hn,h⟩

omit [LinearOrder ι] in
lemma bounded_size (hb : ∃ N, Bound Z d N) :
    0 ≤ size Z d ∧ Bound Z d (size Z d) := by
  obtain ⟨N,hN⟩ := hb
  have he : {R : ℝ | 0 ≤ R ∧ Bound Z d R}.Nonempty :=
    ⟨max N 0,le_max_right _ _,fun i hi x => (hN i hi x).trans (le_max_left _ _)⟩
  exact ⟨le_csInf he (fun _ h => h.1),fun i hi x => le_csInf he (fun _ h => h.2 i hi x)⟩

lemma all_levels (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} [LinearOrder ι] {t : ι → ℝ} {Z : ℕ → ι → ℝ}
      {B M N : ℝ}, Normal t → Chain t Z d B → 0 ≤ B → 0 ≤ M → 0 ≤ N →
      (∀ x, |Z 0 x| ≤ M) → Bound Z d N → Bound Z d (C*(M+B)+(1/2)*N) := by
  choose c hc hh using fun i : Fin d => interpolation i.val (show (0:ℝ) < 1/2 by norm_num)
  have he := Finset.sum_nonneg (s := Finset.univ) (f := c) (fun x _ => (hc x).le)
  refine ⟨(∑ i, c i)+1,by linarith,?_⟩
  intro ι _ t Z B M N ht hg hb hm hn h₀ hu i hi x
  have hi' := hh ⟨i,hi⟩ ht hg hb hm hn h₀ hu hi x
  have hle := Finset.single_le_sum (f := c) (fun j _ => (hc j).le)
    (Finset.mem_univ (⟨i,hi⟩ : Fin d))
  exact hi'.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (hle.trans (lt_add_one _).le) (add_nonneg hm hb)) _)

lemma Chain.weaken (h : Chain t Z d B) (hb : B ≤ C) : Chain t Z d C :=
  ⟨fun i hi => (h.link i hi).weaken hb,h.last⟩

/-- Quantitative first estimate of the integrated speed lemma,
for a unit clock. The upper bound on relative error only depends on d. -/
theorem maximum (d : ℕ) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ {ι : Type} [LinearOrder ι] {t : ι → ℝ}
      {Z : ℕ → ι → ℝ} {B M : ℝ}, Normal t → 0 ≤ B → 0 ≤ M →
      (∃ N, Bound Z d N) → Chain t Z d (δ*size Z d+B) →
      (∀ x, |Z 0 x| ≤ M) → size Z d ≤ C*(M+B) := by
  obtain ⟨C,hc,he⟩ := all_levels d
  have hc' : 0 < C := by linarith
  refine ⟨4*C,1/(4*C),by linarith,by positivity,?_⟩
  intro ι _ t Z B M ht hb hm hu hg h₀
  obtain ⟨hn,hh⟩ := bounded_size hu
  have hh' := he ht hg (by positivity) hm hn h₀ hh
  have h₁ := hh'.size_le (by positivity)
  have h₂ : C*(1/(4*C)*size Z d) = size Z d /4 := by field_simp
  linarith

end IntervalChain
end STLC3
