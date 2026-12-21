/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α μ : ℝ} {R : System.Move} {d k₀ : ℕ}
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}


/-- A consecutive nonempty run at one price scale. The indexing records
the original positions, including the gaps occupied by zero durations. -/
structure GroupWord (f : Family B D F i X univ K) (κ : Type) (N : ℕ) where
  r : Fin n
  idx : Fin N → Fin n
  order : StrictMono idx
  live : ∀ x, f.Live (idx x)
  gap : ∀ x y : Fin N, x.val+1 = y.val →
    ∀ j, idx x < j → j < idx y → ¬ f.Live j
  group : ∀ x z, f.scale z (idx x) = f.scale z r
  letter : κ → Label m
  l : Fin N → κ
  tag : ∀ x, i (idx x) = letter (l x)


namespace GroupWord
variable (G : GroupWord f κ N) {u : ℝ → ℝ} {e : κ}
open FlowWord Tame Tame.Radius Tame.OnStrip

def raw : FlowWord κ N :=
  ⟨fun x => f.segment (G.idx x),G.l,fun b => X.vertex (G.letter b),F,f.common G.r⟩

lemma convert_id (A : Sheet) : A.convertSheet id id 1 1 = A := by
  have he : (fun z => (A.p z).comp (ContinuousLinearMap.id ℝ State)) = A.p := by
    funext z; ext; rfl
  simp only [Sheet.convertSheet,id_eq,one_smul,div_one,fderiv_id,he]

def drawn (e : κ) : Drawn f (G.raw.plain e) G.r where
  idx := G.idx
  order := G.order
  live := G.live
  gap := G.gap
  group := G.group
  χ := id
  ψ := id
  coordinates := linear_coordinates identityMap 0
  zero := rfl
  vertical := by
    change f.covector 0 (fderiv ℝ id 0 (F.point 0 1)) ≠ 0
    simp [covector,Frame.normal]
  state x := (convert_id _).symm
  chart x := by
    change Relates id 0 _ (X.vertex (G.letter (G.l x)))
    rw [G.tag]
    exact ⟨analyticAt_id,Eventually.of_forall fun z => by simp⟩
  field _ := X.velocity_analytic _
  units := Eventually.of_forall fun s => by rw [show (G.raw.plain e).c s = 1 from rfl,one_smul]; rfl
  positive := one_pos
  size _ := ⟨one_pos,same _⟩
  price := (one_mul _).symm

lemma charge_cost (x : Fin N) : G.raw.charge ≲ₐ along tiny (fun s => f.toll s (G.idx x)) := by
  have ht := along_pos.mpr (((f.toll_pos).filter_mono tiny_le).mono fun _ hs => hs.1 (G.idx x))
  rw [toll_scale (G.group x)] at ht ⊢
  have hp := pos_of_mul_pos_right ht (along_pos.mpr ((f.common_pos G.r).filter_mono tiny_le)).le
  have hh := (same (along tiny (f.common G.r))).mul (scalar_unit tiny (scalar_pos.mp hp))
  rw [mul_one] at hh
  exact hh

end GroupWord
end Hierarchy.Family
end STLC3
