/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SampleDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale
variable {Ω : Type} {U : Ultrafilter Ω} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Ω → ℕ → ℝ → E} {Z : Ω → ℕ → ℝ → ℝ}
  {x y z C : Ω → ℝ} {M N H K : Value U} {d n : ℕ}

variable {ι : Type} [LinearOrder ι] {u v p q : ι} {τ : ι → Ω → ℝ} {a b : Ω → ℝ}
  {P : Ω → ℝ → ℝ → Prop} {δ ε : ℝ}


theorem hits_transfer (hl : τ u = a) (hr : τ v = b)
    (hm : MonotoneOn (fun t => along U (τ t)) (Icc u v))
    (h : ∀ᶠ i in U, Hits (Icc (a i) (b i)) n (P i)) :
    Hits (Icc u v) n (fun x y => ∀ᶠ i in U, P i (τ x i) (τ y i)) := by
  subst a b
  intro W hw
  let X (i : Ω) (k : ℕ) := τ (W.a k) i
  let Y (i : Ω) (k : ℕ) := τ (W.b k) i
  have inside (t : ι) (ht : t ∈ Icc u v) : ∀ᶠ i in U, τ t i ∈ Icc (τ u i) (τ v i) := by
    have huv := ht.1.trans ht.2
    exact along_icc.mp ⟨hm (left_mem_Icc.mpr huv) ht ht.1,hm ht (right_mem_Icc.mpr huv) ht.2⟩
  have hb : ∀ᶠ i in U, ∀ j : Fin n,
      X i j ∈ Icc (τ u i) (τ v i) ∧ Y i j ∈ Icc (τ u i) (τ v i) ∧ X i j ≤ Y i j := by
    refine eventually_all.mpr fun j => ?_
    have hh := hw _ j.isLt
    exact (inside _ hh.1).and ((inside _ hh.2).and
      (along_le.mp (hm hh.1 hh.2 (W.le _ j.isLt))))
  have he : ∀ᶠ i in U, ∀ j k : Fin n, j < k → Y i j ≤ X i k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h' : j < k
    · exact (along_le.mp (hm (hw _ j.isLt).2 (hw _ k.isLt).1
        (W.gap _ _ h' k.isLt))).mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (h' e).elim
  apply finite_take
  filter_upwards [h,hb,he] with i hi h₁ h₂
  let s : Series ℝ n := {
    a := X i
    b := Y i
    le := fun j hj => (h₁ ⟨j,hj⟩).2.2
    gap := fun j k h hk => h₂ ⟨j,h.trans hk⟩ ⟨k,hk⟩ h }
  exact hi s fun j hj => ⟨(h₁ ⟨j,hj⟩).1,(h₁ ⟨j,hj⟩).2.1⟩

theorem hits_frequently {R : ℝ → ι → ι → Prop}
    (h : ∀ ε : ℝ, 0 < ε → Hits (Icc u v) n (R ε)) :
    Hits (Icc u v) n (fun p q => ∃ᶠ ε in 𝓝[>] 0, R ε p q) := by
  intro W hw
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ j : Fin n, R ε (W.a j) (W.b j) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨j,hj,he⟩ := h ε hε W hw
    exact ⟨⟨j,hj⟩,he⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp hh.frequently
  exact ⟨_,j.isLt,hj⟩

lemma small_scalar (h : H ≲ₐ K) (hk : 0 ≤ K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), scalar U ε*H ≤ K/100 := by
  obtain ⟨n,hn⟩ := h
  rw [abs_of_nonneg hk] at hn
  have hp : (0:ℝ) < 1/(100*(n+1:ℝ)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hp] with ε he
  have he' := (lt_div_iff₀ (show (0:ℝ) < 100*(n+1:ℝ) by positivity)).mp he.2
  have hε := he.1
  have hs : scalar U ε * (n:Value U) ≤ 1/100 := by
    rw [← along_nat,scalar,← along_mul,← along_num U 100,← along_one U,← along_div,along_le]
    exact Eventually.of_forall fun _ => by linarith
  have hz := (scalar_pos (U := U)).mpr hε
  calc
    _ ≤ scalar U ε*((n:Value U)*K) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) hz.le
    _ ≤ _ := by rw [← mul_assoc]; linarith [mul_le_mul_of_nonneg_right hs hk]

end IntervalChain
end STLC3
