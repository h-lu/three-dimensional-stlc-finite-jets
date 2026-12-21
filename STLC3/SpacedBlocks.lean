/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

def spaced (N k : ℕ) := (N+1)*(k+1)

lemma spaced_pos (N k : ℕ) : 0 < spaced N k := Nat.mul_pos (by omega) (by omega)

lemma spaced_avoid {ι : Type} {l r N : ℕ} (S : Finset ι) (hn : S.card ≤ N)
    (k : ℕ) (hl : l + spaced N k ≤ r) (P : ℕ → ι → Prop)
    (hP : ∀ c e, l ≤ c → c+k < e → e+k ≤ r → ∀ u, P c u → P e u → False) :
    ∃ c, l ≤ c ∧ c+k ≤ r ∧ ∀ u, P c u → u ∉ S := by
  classical
  by_contra! h
  let F : Fin (N+1) → ℕ := fun i => l + i.val*(k+1)
  have h₁ (i : Fin (N+1)) : l ≤ F i := Nat.le_add_right _ _
  have h₂ (i : Fin (N+1)) : F i+k ≤ r := by
    have he := Nat.mul_le_mul_right (k+1) i.isLt
    rw [Nat.succ_mul] at he
    unfold F
    unfold spaced at hl
    omega
  choose T hT hS using fun i => h (F i) (h₁ i) (h₂ i)
  have dif {i j : Fin (N+1)} (he : i < j) : T i ≠ T j := by
    intro he'
    have hx : F i+k < F j := by
      have hw := Nat.mul_le_mul_right (k+1) (show i.val+1 ≤ j.val from he)
      rw [Nat.succ_mul] at hw
      unfold F
      omega
    exact hP (F i) (F j) (h₁ i) hx (h₂ j) (T j) (he' ▸ hT i) (hT j)
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) T
    (fun i _ => hS i) (fun i _ j _ ht => le_antisymm
      (le_of_not_gt fun hg => dif hg ht.symm) (le_of_not_gt fun hg => dif hg ht))
  simp at hc
  omega

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {A : f.Scene b α μ R k} {j' y : Fin n}

variable {c e c' e' : ℕ} {z : Fin n}


lemma Present.extend (hj : h.Present c e j) (hl : l ≤ c) (hr : e ≤ r) :
    h.Present l r j :=
  ⟨⟨(edge_mono f a (Nat.mul_le_mul_right B hl)).trans hj.1.1,(hj.enlarge hr).1.2⟩,hj.2⟩

lemma Present.before (hj : h.Present c e j) (hk : h.Present c' e' j') (he : e ≤ c') :
    j < j' :=
  hj.1.2.trans_le ((edge_mono f a (Nat.mul_le_mul_right B he)).trans hk.1.1)

lemma Present.no_points (h : f.Node a I) (S : Finset (Fin n)) (hn : S.card ≤ N)
    (k : ℕ) (hl : l + spaced N k ≤ r) :
    ∃ c, l ≤ c ∧ c+k ≤ r ∧ ∀ j, h.Present c (c+k) j → j ∉ S :=
  spaced_avoid S hn k hl (fun c j => h.Present c (c+k) j)
    (fun _ _ _ h _ _ hu hv => (hu.before hv h.le).false)

end Node
end Hierarchy.Family

end STLC3
