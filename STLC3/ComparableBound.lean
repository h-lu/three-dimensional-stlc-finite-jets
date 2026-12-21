/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlatWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}


def Fan.comparableBound (H : Fan F X) :=
  H.bands (spaced (Fintype.card (Label m)) 3) + 1

lemma Fan.comparableBound_pos (H : Fan F X) : 0 < H.comparableBound := Nat.succ_pos _

end FastSector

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
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode


lemma Single.impossible {Z : h.Blowup A C w l r t L p} {c e : ℕ}
    {T : Set ℝ} (S : Z.Single c e T d) (ht : GroupLimit X D B) (he : c + 3 ≤ e) : False := by
  have hu := S.upper
  let g : Fin B := ⟨c,by omega⟩
  obtain ⟨j,hj,_⟩ := Z.group_active ht (g := g) S.lower (by change c < _; omega)
  have hp := hj.extend (l := c) (r := e) le_rfl (by change c+1 ≤ _; omega)
  have hf : Z.Flat := fun _ => S.zero_poly ht he
  exact hf.impossible (S.toBand.full hp) (S.zero ht he hp (left_mem_Icc.mpr zero_le_one)).1

include Z in
theorem short (ht : GroupLimit X D B) : r < l + H.comparableBound := by
  by_contra! hn
  rw [Fan.comparableBound,Z.fare.last] at hn
  obtain ⟨c,T,hc⟩ := Z.band (q := spaced (Fintype.card (Label m)) 3) ht (by omega)
  obtain ⟨u,hl,hr,hu⟩ := hc.uniform (q := 3) le_rfl
  have hh := hc.sub hl hr
  have hb := hh.upper
  let g : Fin B := ⟨u,by omega⟩
  obtain ⟨j,hj,hj'⟩ := Z.group_active ht (g := g) hh.lower (show u < p.val by omega)
  have hp := hj.extend (l := u) (r := u+3) le_rfl (show u+1 ≤ _ by omega)
  exact (hh.single hu hp hj').impossible ht le_rfl

end Blowup

theorem Comparable.short (P : h.Comparable V ν l r) (W : h.Window V l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (ht : GroupLimit X D B) : r < l + H.comparableBound := by
  rcases lt_or_ge l r with hp|hp
  · obtain ⟨_,_,_,_,_,⟨Z⟩⟩ := P.blowup W A hc hr hp
    exact Z.short ht
  exact hp.trans_lt (Nat.lt_add_of_pos_right H.comparableBound_pos)

theorem Stable.separated {C : Finset Power} (S : h.Stable V C l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (ht : GroupLimit X D B) (hi : H.Includes C) (hs : l + H.comparableBound ≤ r) :
    h.SeparatedPowers V C l r := by
  have hp := (Nat.lt_add_of_pos_right H.comparableBound_pos).trans_le hs
  rcases S.two_cases A hc hr ht hi hp with ⟨_,_,hP⟩|hP
  · exact ((hP.short S.toWindow A hc hr ht).not_ge hs).elim
  exact hP

end Node
end Hierarchy.Family

end STLC3
