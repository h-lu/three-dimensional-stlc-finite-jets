/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Times
variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {j j' x y z : Fin n}
    {t u v : Times n} {a b c : State} {s r : ℝ}

def inside (x z : Fin n) (t : Times n) : Times n := fun k => if k ∈ Ioo x z then t k else 0

def Supported (x z : Fin n) (t : Times n) := ∀ k, k ∉ Ioo x z → t k = 0

lemma Supported.join (h : Supported x y u) (g : Supported y z v) (hy : y ∈ Ioo x z)
    (r : ℝ) : Supported x z (u + r • unit y + v) := by
  intro k hk
  have he : k ≠ y := by rintro rfl; contradiction
  simp [h k (fun hl => hk ⟨hl.1,hl.2.trans hy.2⟩),g k (fun hl => hk ⟨hy.1.trans hl.1,hl.2⟩),
    unit_apply,he]

lemma Supported.divided (h : Supported x y u) (g : Supported y z v) : Divided y u v :=
  ⟨fun _ he => h _ fun hh => he.not_gt hh.2,fun _ he => g _ fun hh => he.not_gt hh.1⟩

lemma inside_link (hy : y ∈ Ioo x z) (t : Times n) :
    inside x y t + t y • unit y + inside y z t = inside x z t := by
  ext k
  rcases lt_trichotomy k y with he|rfl|he
  · have hf : k < z := he.trans hy.2
    simp [inside,he,hf,he.ne,he.not_gt,unit_apply]
  · simp [inside,hy.1,hy.2,unit_apply]
  have hf : x < k := hy.1.trans he
  simp [inside,he,hf,he.ne',he.not_gt,unit_apply]

lemma add_charge (ρ : Times n) (u v : Times n) : charge ρ (u+v) = charge ρ u+charge ρ v := by
  simp only [charge,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma one_charge (ρ : Times n) (y : Fin n) (r : ℝ) : charge ρ (r • unit y) = ρ y*r := by
  rw [← chargeMap_apply,map_smul,chargeMap_apply,unit_charge,smul_eq_mul,mul_comm]

end Times

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

abbrev Knobs := ℝ × ℝ
abbrev Trial := ℝ × Knobs
abbrev trials := Tame.Preparation.box tiny Knobs

structure Revision (f : Family B D F i X univ K) (x z : Fin n) (L : ℕ)
    (u v : Trial → State) where
  dur : Trial → Times n
  fee : Trial → ℝ
  smooth : AnalyticAt ℝ dur 0
  small : dur 0 = 0
  supported : ∀ᶠ p in trials, Supported x z (dur p)
  live : ∀ᶠ p in trials, ∀ y, ¬f.Live y → dur p y = 0
  base : ∀ᶠ s in tiny, dur (s,0) = inside x z (f.dur s)
  cost : AnalyticAt ℝ fee 0
  free : ∀ᶠ k in 𝓝 (0:Knobs), fee (0,k) = 0
  paid : ∀ᶠ p in trials, charge (f.toll p.1) (dur p) =
    charge (f.toll p.1) (inside x z (f.dur p.1))+p.1^L*fee p
  motion : ∀ᶠ p in trials, endpoint i X (u p) (dur p) = v p

structure Retime (f : Family B D F i X univ K) (j : Fin n) (L : ℕ)
    (u v : Trial → State) where
  dur : Trial → ℝ
  fee : Trial → ℝ
  smooth : AnalyticAt ℝ dur 0
  small : dur 0 = 0
  base : ∀ᶠ s in tiny, dur (s,0) = f.dur s j
  cost : AnalyticAt ℝ fee 0
  free : ∀ᶠ k in 𝓝 (0:Knobs), fee (0,k) = 0
  paid : ∀ᶠ p in trials, f.toll p.1 j*dur p =
    f.toll p.1 j*f.dur p.1 j + p.1^L*fee p
  motion : ∀ᶠ p in trials, X.evolve (corner_cube (i j)) (dur p) (u p) = v p

end Hierarchy.Family

end STLC3
