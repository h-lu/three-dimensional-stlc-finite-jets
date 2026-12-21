/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {α : Type} {U : Ultrafilter α} {x y z : α → ℝ} {r s : ℝ}


lemma dominated_iff : along U x ≲ₐ along U y ↔
    ∃ n : ℕ, ∀ᶠ i in U, |x i| ≤ (n : ℝ)*|y i| := by
  unfold Dominated
  apply exists_congr
  intro n
  rw [← along_abs,← along_abs,← along_nat,← along_mul,along_le]

lemma faint_iff : along U x ≪ₐ along U y ↔
    ∀ n : ℕ, ∀ᶠ i in U, (n : ℝ)*|x i| ≤ |y i| := by
  unfold Faint
  apply forall_congr'
  intro n
  rw [← along_abs,← along_abs,← along_nat,← along_mul,along_le]

lemma at_most (h : along U x ≲ₐ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in U, x i ≤ C := by
  obtain ⟨n,hn⟩ := dominated_iff.mp (show along U x ≲ₐ along U (fun _ => 1) from h)
  refine ⟨(n:ℝ)+1,by simp,?_⟩
  filter_upwards [hn] with i hi
  simp only [abs_one,mul_one] at hi
  exact (le_abs_self _).trans (hi.trans (le_add_of_nonneg_right zero_le_one))

lemma eventually_small (h : along U x ≪ₐ 1) (hr : 0 < r) :
    ∀ᶠ i in U, |x i| < r := by
  have he := (h.trans (scalar_unit U hr)).lt (scalar_pos.mpr hr)
  rwa [← along_abs,scalar,along_lt] at he

lemma infinitesimal : along U x ≪ₐ 1 ↔ Tendsto x (U : Filter α) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h r hr
    simpa [Real.dist_eq] using eventually_small h hr
  intro h
  rw [← along_one U,faint_iff]
  intro n
  filter_upwards [h (1/((n:ℝ)+1)) (by positivity)] with i hi
  simp only [Real.dist_eq,sub_zero,lt_div_iff₀ (show (0:ℝ)<n+1 by positivity)] at hi
  rw [abs_one]
  linarith [abs_nonneg (x i)]

lemma select_eventually {β : Type} [Nonempty β] {P : α → β → Prop}
    (h : ∀ᶠ i in U, ∃ t, P i t) :
    ∃ f : α → β, ∀ᶠ i in U, P i (f i) := by
  classical
  have hp (i : α) : ∃ t, (∃ t, P i t) → P i t := by
    by_cases h' : ∃ t, P i t
    · exact ⟨_,fun _ => h'.choose_spec⟩
    exact ⟨Classical.arbitrary β,fun e => (h' e).elim⟩
  choose f hf using hp
  exact ⟨f,h.mono hf⟩

lemma finite_take {n : ℕ} {P : α → ℕ → Prop}
    (h : ∀ᶠ i in U, ∃ k < n, P i k) : ∃ k < n, ∀ᶠ i in U, P i k := by
  have hg : ∀ᶠ i in U, ∃ k : Fin n, P i k := by
    filter_upwards [h] with i hi
    obtain ⟨k,hk,he⟩ := hi
    exact ⟨⟨k,hk⟩,he⟩
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp hg
  exact ⟨_,k.isLt,hk⟩

lemma along_icc {a b t : α → ℝ} :
    along U t ∈ Icc (along U a) (along U b) ↔ ∀ᶠ i in U, t i ∈ Icc (a i) (b i) := by
  simp only [Set.mem_Icc,along_le,eventually_and]

lemma interval_max {a b : α → ℝ} {f : α → ℝ → ℝ} {K : Value U}
    (hc : ∀ᶠ i in U, a i ≤ b i ∧ ContinuousOn (f i) (Icc (a i) (b i)))
    (he : ∀ t, along U t ∈ Icc (along U a) (along U b) →
      along U (fun i => f i (t i)) ≲ₐ K) :
    ∃ M : α → ℝ, along U M ≲ₐ K ∧
      ∀ᶠ i in U, ∀ t ∈ Icc (a i) (b i), f i t ≤ M i := by
  have hm : ∀ᶠ i in U, ∃ t ∈ Icc (a i) (b i),
      ∀ z ∈ Icc (a i) (b i), f i z ≤ f i t := by
    filter_upwards [hc] with i hi
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hi.1) hi.2
  obtain ⟨t,ht⟩ := select_eventually hm
  exact ⟨_,he t (along_icc.mpr (ht.mono fun _ h => h.1)),ht.mono fun _ h => h.2⟩

lemma take_forall {β : Type} [Nonempty β] {P Q : α → β → Prop}
    (h : ∀ f : α → β, (∀ᶠ i in U, P i (f i)) → ∀ᶠ i in U, Q i (f i)) :
    ∀ᶠ i in U, ∀ b, P i b → Q i b := by
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall] at hh
  obtain ⟨f,hf⟩ := select_eventually hh
  exact ((h f (hf.mono fun _ he => he.1)).and (hf.mono fun _ he => he.2)).exists.elim
    fun _ he => he.2 he.1

end Scale
end STLC3
