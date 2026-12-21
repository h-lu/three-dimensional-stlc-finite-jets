/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandChange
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
variable {Z : h.Blowup A C w l r t L p}
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode

namespace Band
variable (R₀ : Z.Band c e T)
include R₀


lemma ordered (hx : x ∈ T) (U : Z.Change c e j j') (W : Z.Change c e y z)
    (he : j < y) :
    Mode.Ordered (Z.rank x j) (Z.rank x j') (Z.rank x y) (Z.rank x z) := by
  let P (u v : Fin n) := ∀ u' v', Z.Change c e u u' → Z.Change c e v v' →
    Mode.Ordered (Z.rank x u) (Z.rank x u') (Z.rank x v) (Z.rank x v')
  suffices P j y from this j' z U W
  refine interval_induction P j y ?_ he
  intro u v _ _ huv ih u' v' H K
  by_cases hd : ∃ z ∈ Ioo u v, z ∈ Z.changes c e
  · obtain ⟨z,hz,hh⟩ := hd
    obtain ⟨z',hz'⟩ := Z.mem_changes.mp hh
    exact ((ih z hz).1 _ _ H hz').trans ((ih z hz).2 _ _ hz' K)
  refine R₀.adjacent hx H K (H.ordered K.toJump huv) (R₀.even_of_avoid H.dst K.src ?_)
  exact fun z hz hh => hd ⟨z,⟨H.forward.trans_le hz.1,hz.2⟩,hh⟩

lemma distinct (hj : j ∈ Z.changes c e) (hk : j' ∈ Z.changes c e) (he : j < j') :
    i j ≠ i j' := by
  obtain ⟨u,hu⟩ := Z.mem_changes.mp hj
  obtain ⟨v,hv⟩ := Z.mem_changes.mp hk
  have hx := R₀.mem _ hu.src _ (left_mem_Icc.mpr zero_le_one)
  intro h
  apply (R₀.ordered hx hu hv he).ne
  rw [rank,rank,h]

theorem count : (Z.changes c e).card ≤ Fintype.card (Label m) := by
  apply Finset.card_le_card_of_injOn (t := Finset.univ) i (fun _ _ => Finset.mem_univ _)
  intro u hu v hv he
  exact le_antisymm (le_of_not_gt fun hg => R₀.distinct hv hu hg he.symm)
    (le_of_not_gt fun hg => R₀.distinct hu hv hg he)

lemma uniform {q : ℕ} (hs : c + spaced (Fintype.card (Label m)) q ≤ e) :
    ∃ u, c ≤ u ∧ u+q ≤ e ∧
      ∀ j j', h.Present u (u+q) j → h.Present u (u+q) j' → Z.Even j j' := by
  obtain ⟨u,hl,hr,hh⟩ := Present.no_points h _ R₀.count q hs
  refine ⟨u,hl,hr,fun _ _ hj hk => R₀.even_of_avoid (hj.extend hl hr) (hk.extend hl hr) ?_⟩
  intro y hy h'
  obtain ⟨z,hz⟩ := Z.mem_changes.mp h'
  exact hh _ ⟨hj.1.between hk.1 ⟨hy.1,hy.2.le⟩,hz.src.2⟩ h'

end Band
end Blowup
end Node
end Hierarchy.Family

end STLC3
