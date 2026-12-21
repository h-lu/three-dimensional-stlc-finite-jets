/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandCount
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


lemma first_active (hj : h.Present c e j) (hk : h.Present c e j') (he : j ≤ j')
    (hb : Z.active j') :
    ∃ y ∈ Icc j j', h.Present c e y ∧ Z.active y ∧ Z.point j 0 = Z.point y 0 := by
  classical
  let S := (Finset.Icc j j').filter Z.active
  have hs : S.Nonempty := ⟨j',Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he,le_rfl⟩,hb⟩⟩
  let y := S.min' hs
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp (S.min'_mem hs)
  have hw : y ∈ Icc j j' := Finset.mem_Icc.mp hy
  have hp := R₀.mid hj hk hw ha
  refine ⟨y,hw,hp,ha,?_⟩
  have hm (z) (hz : j ≤ z) (hz' : z < y) : ¬ Z.active z := fun h =>
    hz'.not_ge (S.min'_le z (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hz,hz'.le.trans hw.2⟩,h⟩))
  rcases hw.1.eq_or_lt with hh|hh
  · rw [hh]
  have ht := Z.skip (R₀.full hj) (R₀.full hp) hh
    (R₀.off hj hp (by rintro ⟨z,hz,hh⟩; exact hm z hz.1.le hz.2 hh))
  exact (Z.point_fixed (R₀.full hj) (hm j le_rfl hh) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).trans (ht.reading _ _)

lemma last_active (hj : h.Present c e j) (hk : h.Present c e j') (he : j ≤ j')
    (ha : Z.active j) :
    ∃ y ∈ Icc j j', h.Present c e y ∧ Z.active y ∧ Z.point j' 1 = Z.point y 1 := by
  classical
  let S := (Finset.Icc j j').filter Z.active
  have hs : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,he⟩,ha⟩⟩
  let y := S.max' hs
  obtain ⟨hy,hb⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  have hw : y ∈ Icc j j' := Finset.mem_Icc.mp hy
  have hp := R₀.mid hj hk hw hb
  refine ⟨y,hw,hp,hb,?_⟩
  have hm (z) (hz : z ≤ j') (hz' : y < z) : ¬ Z.active z := fun h =>
    hz'.not_ge (S.le_max' z (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hw.1.trans hz'.le,hz⟩,h⟩))
  rcases hw.2.eq_or_lt with hh|hh
  · rw [hh]
  have ht := Z.skip (R₀.full hp) (R₀.full hk) hh
    (R₀.off hp hk (by rintro ⟨z,hz,hh⟩; exact hm z hz.2.le hz.1 hh))
  exact ((ht.reading _ _).trans (Z.point_fixed (R₀.full hk) (hm j' le_rfl hh)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one))).symm

end Band
end Blowup
end Node
end Hierarchy.Family

end STLC3
