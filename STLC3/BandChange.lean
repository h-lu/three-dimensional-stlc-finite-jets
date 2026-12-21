/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandTrail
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


variable (Z)

structure Change (c e : ℕ) (j j' : Fin n) : Prop extends Z.Jump j j' where
  src : h.Present c e j
  dst : h.Present c e j'
  strict : (Z.force (i j) (i j')).eval (Z.point j 1).1 < 0

def rank (x : ℝ) (j : Fin n) := (Z.mode (i j)).ratio (w.ratio w.y) x

def changes (c e : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ j', Z.Change c e j j'

open Classical in
lemma mem_changes : j ∈ Z.changes c e ↔ ∃ j', Z.Change c e j j' := by
  simp [changes]

variable {Z}
namespace Band
variable (R₀ : Z.Band c e T)
include R₀

lemma change (hj : h.Present c e j) (hk : h.Present c e j')
    (J : Z.Jump j j') (hf : Z.force (i j) (i j') ≠ 0) : Z.Change c e j j' := by
  refine ⟨J,hj,hk,(Z.switch_order J (R₀.clear _ hj)).lt_of_ne ?_⟩
  exact fun he => hf ((R₀.reg.fr _ _).zero
    (R₀.mem _ hj _ (right_mem_Icc.mpr zero_le_one)) he)

lemma even_of_avoid (hj : h.Present c e j) (hk : h.Present c e j')
    (he : ∀ y ∈ Ico j j', y ∉ Z.changes c e) : Z.Even j j' := by
  intro u v hu hv J
  have hw := J.forward.trans_le hv
  by_contra hn
  exact he u ⟨hu,hw⟩ (Z.mem_changes.mpr ⟨v,R₀.change (R₀.mid hj hk ⟨hu,hw.le⟩ J.source)
    (R₀.mid hj hk ⟨hu.trans J.forward.le,hv⟩ J.target) J hn⟩)

lemma adjacent (hx : x ∈ T) (U : Z.Change c e j j') (W : Z.Change c e y z)
    (he : j' ≤ y) (hf : Z.Even j' y) :
    Mode.Ordered (Z.rank x j) (Z.rank x j') (Z.rank x y) (Z.rank x z) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hv : Z.point j 1 = Z.point j' 0 := U.linked.reading _ _
  have hw : Z.point y 1 = Z.point z 0 := W.linked.reading _ _
  obtain ⟨ha,hb⟩ := R₀.trails U.dst W.src he U.target W.source hf
  have hₐ := (R₀.route U.src U.source).trail
  have hᵦ := (R₀.route W.dst W.target).trail
  change Z.trail (i j) (Z.point j 0) (Z.point j 1) at hₐ
  change Z.trail (i z) (Z.point z 0) (Z.point z 1) at hᵦ
  have hs := U.strict
  rw [hv] at hs hₐ
  rw [← hw] at hᵦ
  exact R₀.reg.bridge hx (R₀.mem _ U.dst _ h₀) (R₀.mem _ W.src _ h₁)
    ha hb hₐ.dst hᵦ.src hₐ.last hᵦ.first hs W.strict

end Band
end Blowup
end Node
end Hierarchy.Family

end STLC3
