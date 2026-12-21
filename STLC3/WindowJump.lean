/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LinkedPieces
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
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable (Z : h.Blowup A C w l r t L p)

include Z in
lemma skip (hj : h.Present l r j) (hj' : h.Present l r j') (hlt : j < j')
    (hg : ∀ y ∈ Ioo j j', (Z.piece y).τ = 0) : (Z.piece j).linked (Z.piece j') := by
  let P := fun u v : Fin n => f.Live u → f.Live v → (Z.piece u).linked (Z.piece v)
  suffices P j j' from this hj.2 hj'.2
  refine interval_induction P j j' ?_ hlt
  intro u v hu hv huv ih hlu hlv
  have hp : h.Present l r u := ⟨hj.1.between hj'.1 hu,hlu⟩
  have hq : h.Present l r v := ⟨hj.1.between hj'.1 hv,hlv⟩
  by_cases hd : ∃ z ∈ Ioo u v, f.Live z
  · obtain ⟨z,hz,hh⟩ := hd
    have h₁ := hu.1.trans_lt hz.1
    have h₂ := hz.2.trans_le hv.2
    have hz' : h.Present l r z := ⟨hj.1.between hj'.1 ⟨h₁.le,h₂.le⟩,hh⟩
    exact ((ih z hz).1 hlu hh).skip ((ih z hz).2 hh hlv) (Z.laws hz') (hg z ⟨h₁,h₂⟩)
  exact Z.magnitude.linked Z.fare Z.window A hp hq huv (fun z h₁ h₂ he => hd ⟨z,⟨h₁,h₂⟩,he⟩)

structure Jump (j j' : Fin n) : Prop where
  left : h.Present l p.val j
  right : h.Present l p.val j'
  forward : j < j'
  source : 0 < (Z.piece j).τ
  target : 0 < (Z.piece j').τ
  gap : ∀ y ∈ Ioo j j', (Z.piece y).τ = 0

variable {Z}
namespace Jump
variable (J : Z.Jump j j')
include J

lemma first : h.Present l r j := Z.whole J.left
lemma last : h.Present l r j' := Z.whole J.right
lemma between (hy : y ∈ Icc j j') : h.InWindow l r y := J.first.1.between J.last.1 hy
lemma linked : (Z.piece j).linked (Z.piece j') := Z.skip J.first J.last J.forward J.gap

lemma ordered {z : Fin n} (K : Z.Jump y z) (hh : j < y) : j' ≤ y :=
  le_of_not_gt fun he => K.source.ne' (J.gap y ⟨hh,he⟩)

lemma unique {z : Fin n} (K : Z.Jump j z) : j' = z := by
  rcases lt_trichotomy j' z with he|he|he
  · exact (J.target.ne' (K.gap j' ⟨J.forward,he⟩)).elim
  · exact he
  exact (K.target.ne' (J.gap z ⟨K.forward,he⟩)).elim

end Jump
end Blowup
end Node
end Hierarchy.Family

end STLC3
