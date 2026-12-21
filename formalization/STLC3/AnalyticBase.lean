/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GermNormalize
public import STLC3.AnalyticTests
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

/-- A family of real functions on a filter closed under arithmetic,
positive integer roots and analytic substitution at a finite limit.
The filter settles the order of any two members. -/
structure Base (l : Filter α) where
  proper : NeBot l
  known : (α → ℝ) → Prop
  congr : ∀ {f g}, known f → f =ᶠ[l] g → known g
  const : ∀ c, known (fun _ => c)
  add : ∀ {f g}, known f → known g → known (fun x => f x + g x)
  mul : ∀ {f g}, known f → known g → known (fun x => f x * g x)
  inv : ∀ {f}, known f → known (fun x => (f x)⁻¹)
  root : ∀ {f} {n : ℕ}, 0 < n → known f → (∀ᶠ x in l, 0 < f x) →
    known (fun x => f x ^ (n:ℝ)⁻¹)
  analytic : ∀ {ι : Type} [Fintype ι] {p : α → ι → ℝ} {a : ι → ℝ} {F : (ι → ℝ) → ℝ},
    (∀ i, known (fun x => p x i)) → Tendsto p l (𝓝 a) → AnalyticAt ℝ F a →
      known (fun x => F (p x))
  sign : ∀ {f}, known f → (∀ᶠ x in l, f x = 0) ∨ (∀ᶠ x in l, f x < 0) ∨ (∀ᶠ x in l, 0 < f x)

namespace Base

variable (K : Base l) {f g : α → ℝ}

lemma neg (h : K.known f) : K.known (fun x => -f x) :=
  K.congr (K.mul (K.const (-1)) h) (Eventually.of_forall fun _ => neg_one_mul _)

lemma sub (hf : K.known f) (hg : K.known g) : K.known (fun x => f x - g x) :=
  K.add hf (K.neg hg)

lemma div (hf : K.known f) (hg : K.known g) : K.known (fun x => f x / g x) :=
  K.congr (K.mul hf (K.inv hg)) (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)

lemma pow (hf : K.known f) (n : ℕ) : K.known (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using K.const 1
  | succ n ih => simpa only [pow_succ] using K.mul ih hf

lemma compare (hf : K.known f) (hg : K.known g) :
    (∀ᶠ x in l, f x = g x) ∨ (∀ᶠ x in l, f x < g x) ∨ (∀ᶠ x in l, g x < f x) := by
  simpa only [sub_eq_zero,sub_neg,sub_pos] using K.sign (K.sub hf hg)

lemma dichotomy (hf : K.known f) (hg : K.known g) :
    (∀ᶠ x in l, f x ≤ g x) ∨ (∀ᶠ x in l, g x < f x) := by
  rcases K.compare hf hg with h|h|h
  · exact Or.inl (h.mono fun _ he => he.le)
  · exact Or.inl (h.mono fun _ he => he.le)
  · exact Or.inr h

lemma transfer_lt {L : Filter α} [NeBot L] (hl : L ≤ l) (hf : K.known f) (hg : K.known g)
    (h : ∀ᶠ x in L, f x < g x) : ∀ᶠ x in l, f x < g x := by
  rcases K.dichotomy hg hf with he|he
  · obtain ⟨x,hx,hx'⟩ := (h.and (he.filter_mono hl)).exists
    exact (hx.not_ge hx').elim
  · exact he

lemma abs (hf : K.known f) : K.known (fun x => |f x|) := by
  rcases K.dichotomy (K.const 0) hf with he|he
  · exact K.congr hf (he.mono fun _ hx => (abs_of_nonneg hx).symm)
  exact K.congr (K.neg hf) (he.mono fun _ hx => (abs_of_neg hx).symm)

lemma max (hf : K.known f) (hg : K.known g) : K.known (fun x => max (f x) (g x)) := by
  rcases K.dichotomy hf hg with he|he
  · exact K.congr hg (he.mono fun _ hx => (max_eq_right hx).symm)
  exact K.congr hf (he.mono fun _ hx => (max_eq_left hx.le).symm)

lemma finite_limit {L : Filter α} [NeBot L] (hl : L ≤ l) (hf : K.known f)
    {a : ℝ} (ha : Tendsto f L (𝓝 a)) : Tendsto f l (𝓝 a) := by
  apply tendsto_order.mpr
  exact ⟨fun b hb => K.transfer_lt hl (K.const b) hf (ha.eventually (lt_mem_nhds hb)),
    fun b hb => K.transfer_lt hl hf (K.const b) (ha.eventually (gt_mem_nhds hb))⟩

lemma limit (hf : K.known f) {C : ℝ} (hh : ∀ᶠ x in l, |f x| ≤ C) :
    ∃ a : ℝ, Tendsto f l (𝓝 a) := by
  let := K.proper
  let u := Ultrafilter.of l
  have he : ∀ᶠ x in u, f x ∈ Icc (-C) C :=
    (hh.filter_mono (Ultrafilter.of_le _)).mono fun _ h => abs_le.mp h
  have hm : Icc (-C) C ∈ u.map f := he
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨a,K.finite_limit (Ultrafilter.of_le l) hf ha⟩

end Base
end Tame
end STLC3
