/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LargeSet

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Param

variable {D : ℕ} {A : Type*} [TopologicalSpace A] {S : Set A}

/-- Smaller indices denote deeper levels. They have been fixed by
the time the parameter at index d tends to zero. -/
def Tail (d : Fin D) (y x : Fin D → ℕ) :=
  (∀ k < d, x k = y k) ∧ ∀ k, d ≤ k → x d ≤ x k

lemma avoid {R : Fin D → (Fin D → ℕ) → Prop}
    (h : ∀ d y, ∃ N, ∀ x, Tail d y x → N ≤ x d → ¬ R d x)
    (r : ℕ) (hr : r ≤ D) :
    ∃ y : Fin D → ℕ, Monotone y ∧ ∀ x, Monotone x →
      (∀ k : Fin D, k.val < r → x k = y k) → ∀ d : Fin D, d.val < r → ¬R d x := by
  induction r with
  | zero => exact ⟨fun _ => 0,monotone_const,fun _ _ _ _ h => by omega⟩
  | succ r ih =>
    obtain ⟨y,hy,hh⟩ := ih (by omega)
    let d : Fin D := ⟨r,hr⟩
    obtain ⟨N,hN⟩ := h d y
    let z := fun k => if k < d then y k else max (y d) N
    have hz : Monotone z := by
      intro i j hij
      unfold z
      split_ifs with hi hj hj
      · exact hy hij
      · exact (hy hi.le).trans (le_max_left _ _)
      · exact (hi (hij.trans_lt hj)).elim
      · exact le_rfl
    refine ⟨z,hz,?_⟩
    intro x hx he i hi
    have h' (k : Fin D) (hk : k.val < r) : x k = y k := by
      rw [he k (by omega)]
      exact ite_eq_left hk
    by_cases hi' : i.val < r
    · exact hh x hx h' i hi'
    have h₀ : i = d := Fin.ext (by change i.val = r; omega)
    subst i
    apply hN x ⟨h',fun k hk => hx hk⟩
    rw [he d (by exact Nat.lt_succ_self _)]
    simp [z]

/-- A diagonal choice in a finite hierarchy. No definability or
regularity of the initial choice of depth is required. -/
theorem depth {R : Fin D → (Fin D → ℕ) → Prop}
    (h : ∀ x, ∃ d, R d x) :
    ∃ d y, ∀ N, ∃ x, Tail d y x ∧ N ≤ x d ∧ R d x := by
  by_contra! hn
  obtain ⟨y,hy,h'⟩ := avoid hn D le_rfl
  obtain ⟨d,hd⟩ := h y
  exact h' y hy (fun _ _ => rfl) d d.isLt hd

theorem common_depth {R : A → Fin D → (Fin D → ℕ) → Prop}
    (hs : Large S) (h : ∀ p ∈ S, ∀ x, ∃ d, R p d x) :
    ∃ d y, Large {p ∈ S | ∀ N, ∃ x, Tail d y x ∧ N ≤ x d ∧ R p d x} := by
  let P := fun p (a : Fin D × (Fin D → ℕ)) =>
    ∀ N, ∃ x, Tail a.1 a.2 x ∧ N ≤ x a.1 ∧ R p a.1 x
  obtain ⟨⟨d,y⟩,he⟩ := hs.choose (R := P) fun p hp => by
    obtain ⟨d,y,he⟩ := depth (h p hp)
    exact ⟨(d,y),he⟩
  exact ⟨d,y,he⟩

end Hierarchy
end STLC3
