/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LightCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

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
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


def Cell (_h : f.Node a I) (g : Fin B) (l r : ℕ) (j : Fin n) :=
  j.val ∈ Ico (edge f a (g.val*B+l)) (edge f a (g.val*B+r)) ∧ f.Live j

lemma Cell.present (hj : h.Cell g l r j) (hr : r ≤ B) : h.Present g.val (g.val+1) j := by
  refine ⟨⟨(edge_mono f a (Nat.le_add_right _ _)).trans hj.1.1,hj.1.2.trans_le ?_⟩,hj.2⟩
  rw [Nat.succ_mul]
  exact edge_mono f a (Nat.add_le_add_left hr _)

lemma Cell.extend (hj : h.Cell g l r j) (hl : c ≤ l) (hr : r ≤ e) : h.Cell g c e j :=
  ⟨⟨(edge_mono f a (Nat.add_le_add_left hl _)).trans hj.1.1,
    hj.1.2.trans_le (edge_mono f a (Nat.add_le_add_left hr _))⟩,hj.2⟩

lemma Cell.before (hj : h.Cell g l r j) (hy : h.Cell g c e y) (he : r ≤ c) : j < y :=
  Fin.lt_def.mpr (hj.1.2.trans_le ((edge_mono f a (Nat.add_le_add_left he _)).trans hy.1.1))

lemma Cell.between (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : y ∈ Icc j j')
    (hy : f.Live y) : h.Cell g l r y :=
  ⟨⟨hj.1.1.trans he.1,lt_of_le_of_lt he.2 hj'.1.2⟩,hy⟩

lemma Cell.avoid (h : f.Node a I) (g : Fin B) (S : Finset (Fin n)) (hn : S.card ≤ N)
    (k : ℕ) (hl : l + spaced N k ≤ r) :
    ∃ c, l ≤ c ∧ c+k ≤ r ∧ ∀ j, h.Cell g c (c+k) j → j ∉ S :=
  spaced_avoid S hn k hl (fun c j => h.Cell g c (c+k) j)
    (fun _ _ _ he _ _ hu hv => (hu.before hv he.le).false)

def Selected (_h : f.Node a I) (j : Fin n) :=
  ∃ L R, cycles (B*B) I = L ++ i j :: R ∧
    j.val = a + L.length * stride B f.depth.val + width B f.depth.val

lemma select (h : f.Node a I) (g : Fin B) (ht : t < B) (hd : d ∈ I) :
    ∃ j, h.Cell g t (t+1) j ∧ i j = d ∧ h.Selected j := by
  have hb := Nat.mul_le_mul_right B g.isLt
  rw [Nat.succ_mul] at hb
  obtain ⟨L,R,he,h₁,h₂⟩ := split_cycle (B := B) (t := g.val*B+t) (by omega) hd
  obtain ⟨j,hj,hi,hp⟩ := h.mark he
  refine ⟨j,⟨?_,hj⟩,hi,L,R,by rwa [hi],hp⟩
  rw [h.depth] at h₁ h₂
  have hv := Nat.mul_le_mul_right (stride B f.depth.val) h₁
  have hu := Nat.mul_le_mul_right (stride B f.depth.val) h₂
  rw [Nat.succ_mul] at hu
  rw [hp,mem_Ico,← Nat.add_assoc,edge,edge]
  unfold stride at *
  omega

end Node
end Hierarchy.Family

end STLC3
