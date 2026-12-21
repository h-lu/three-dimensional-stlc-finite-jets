/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowAngle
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
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode


def extent (c e : ℕ) : Set ℝ := {x |
  (∃ j, h.Present c e j ∧ (Z.point j 0).1 ≤ x) ∧
    (∃ j, h.Present c e j ∧ x ≤ (Z.point j 1).1)}

lemma connected (c e : ℕ) : (Z.extent c e).OrdConnected := by
  constructor
  rintro u ⟨⟨a,ha,ha'⟩,_⟩ v ⟨_,b,hb,hb'⟩ x ⟨hu,hv⟩
  exact ⟨⟨a,ha,ha'.trans hu⟩,b,hb,hv.trans hb'⟩

lemma within (hl : l ≤ c) (he : e ≤ p.val) (hj : h.Present c e j)
    (hx : x ∈ Icc (0:ℝ) 1) : (Z.point j x).1 ∈ Z.extent c e := by
  have hh := Z.point_bounds (hj.extend hl he) hx
  exact ⟨⟨j,hj,hh.1⟩,j,hj,hh.2⟩

lemma group_active (ht : GroupLimit X D B) (hl : l ≤ g.val) (hg : g.val < p.val) :
    ∃ j, h.Present g.val (g.val+1) j ∧ Z.active j := by
  obtain ⟨x,hx⟩ := Z.window.moves A Z.common Z.ready ht hl
    (show g.val < r by rw [Z.fare.last]; omega)
  exact ⟨_,Present.index x le_rfl (Nat.lt_succ_self _),hx⟩

lemma separate (ht : GroupLimit X D B) (hl : l ≤ c) (hg : e < c') (he : e' ≤ p.val)
    (hx : x ∈ Z.extent c e) (hy : x ∈ Z.extent c' e') : False := by
  obtain ⟨j,hj,hx⟩ := hx.2
  obtain ⟨j',hk,hy⟩ := hy.1
  have hm : c < e := lt_of_not_ge fun hn => (hj.before hj hn).false
  have hn : c' < e' := lt_of_not_ge fun hn => (hk.before hk hn).false
  let g : Fin B := ⟨e,by omega⟩
  obtain ⟨y,hh,ha⟩ := Z.group_active (g := g) ht (hl.trans hm.le) (by change e < _; omega)
  have hp := hh.extend (l := l) (r := p.val) (hl.trans hm.le) (by change e+1 ≤ _; omega)
  have h₁ := Z.angle_order (hj.extend hl (by omega)) hp (hj.before hh le_rfl)
  have h₂ := Z.angle_order hp (hk.extend (by omega) he) (hh.before hk hg)
  exact ((Z.advances hp ha).not_ge ((h₂.trans hy).trans (hx.trans h₁)))

lemma without_points (ht : GroupLimit X D B) (hl : l ≤ c) (he : e ≤ p.val)
    (S : Finset ℝ) (hn : S.card ≤ N) (k : ℕ) (hs : c + spaced N k ≤ e) :
    ∃ u, c ≤ u ∧ u+k ≤ e ∧ ∀ x ∈ Z.extent u (u+k), x ∉ S :=
  spaced_avoid S hn k hs (fun u x => x ∈ Z.extent u (u+k))
    (fun _ _ h₁ h₂ h₃ _ => Z.separate ht (hl.trans h₁) h₂ (h₃.trans he))

end Blowup
end Node
end Hierarchy.Family

end STLC3
