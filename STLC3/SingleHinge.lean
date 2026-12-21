/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HingeRows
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


open Hinge Param PrefixForm
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ} {j' : Fin n}


def onePair (e : j < j') (σ u v : ℝ) : Pairs (Fin 1) (Fin n) :=
  ⟨fun _ => j,fun _ => j',fun _ => σ,fun _ => u,fun _ => v,fun _ => e,
    fun a b h => False.elim (by omega)⟩

def Tested (f : Family B D F i X univ K) (s : ℝ) (j j' : Fin n) (σ u v : ℝ) :=
  ∀ g : f.moving.Regular i X (f.center s), let A := f.extended s g
    F.P (A.D (A.variation j j' σ u v)) = 0

theorem Realizes.test (h : f.Realizes P Q b c) (hj : f.Live j) (hj' : f.Live j')
    (e : j < j') :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ σ u v : ℝ, f.Tested s j j' σ u v →
      σ*(σ*f.hatAt s j + (f.rate s j*u + f.rate s j'*v)) +
        (σ*f.billAt s j + (f.toll s j*u + f.toll s j'*v)) *
          (σ*f.lossAt s j + (u*f.rowAt s j + v*f.rowAt s j')) ≤
        u*v*f.skew s j j' - σ*(v*f.intervening s j j') := by
  filter_upwards [h.switch_min hj hj',h.charges,f.moving_regular] with s ht hc g σ u v hz
  let p := onePair e σ u v
  let A := f.extended s g
  have hv : ∀ a, ∃ t : ℝ, A.D (p.vector A a) = t • F.point 0 1 := by
    intro a
    refine ⟨F.Z (A.D (p.vector A a)),?_⟩
    let x := A.D (p.vector A a)
    have hp : F.P x = 0 := hz g
    have he := F.point_coord x
    rw [hp] at he
    simpa only [Frame.point,← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one] using he.symm
  have hr := Pairs.from_charges (P := p) (k := fun _ => F.point 0 1)
    (hc g).1 (hc g).2 (fun _ => ⟨hj,hj'⟩) (fun _ => by simp [covector,Frame.normal]) hv
    0 0 le_rfl
  have hh : 0 ≤ p.mixed A 0 0 := ht g σ u v (hz g)
  rw [hr,ite_eq_left rfl] at hh
  simp only [p,onePair,Pairs.diag,Pairs.row,Pairs.cost,f.terminal_cross,
    f.extended_between,add_apply,smul_apply,smul_eq_mul] at hh
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp hh)

end Hierarchy.Family

end STLC3
