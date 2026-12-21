/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}
open Tame.OnStrip

namespace Normalized
variable (h : A.Normalized F w t L) (D₀ : C.Model w t L i)
include h

lemma linked {T U : ℝ} (hB : B.Normalized F w t L)
    (he : ∀ᶠ s in tiny, A.q (s,1) = B.q (s,0) ∧ A.p (s,1) = B.p (s,0)) :
    (A.piece F w t L T).linked (B.piece F w t L U) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := he.mono fun s h => congrArg (Box.axes F).symm h.1
  have hp (v : State) := he.mono fun s h => DFunLike.congr_fun h.2 v
  exact ⟨Prod.ext (h.x.equal hB.x h₁ h₀ (hu.mono fun _ e => congrArg Prod.fst e))
    (Prod.ext (h.y.equal hB.y h₁ h₀ (hu.mono fun _ e => congrArg (fun z : Space => z.2.1) e))
      (h.z.equal hB.z h₁ h₀ (hu.mono fun _ e => congrArg (fun z : Space => z.2.2) e))),
    Prod.ext (h.p.equal hB.p h₁ h₀ (hp F.ex))
      (Prod.ext (h.q.equal hB.q h₁ h₀ (hp F.ey)) ((h.hv 1 h₁).trans (hB.hv 0 h₀).symm))⟩

end Normalized
end Transport.Sheet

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

def limiting (f : Family B D F i X univ K) (C : Lens V) (w : PlaneWeight) (t L : ℕ) (j : Fin n) :=
  (f.record C j).piece F w t L (f.unitTime V w j)

namespace Magnitude
variable (M : h.Magnitude C w l r A₀ L) (P : h.Fare V w l r t A₀ p)
    (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k)
include M P W A

lemma linked {j' : Fin n} (hj : h.Present l r j) (hj' : h.Present l r j') (hlt : j < j')
    (he : ∀ y, j < y → y < j' → ¬ f.Live y) :
    (limiting f C w t L j).linked (limiting f C w t L j') := by
  apply (M.normalized P W A hj).linked (M.normalized P W A hj')
  filter_upwards [(f.common_endpoint _ hlt he).filter_mono tiny_le] with s hs
  simp only [record,Sheet.convertSheet,hs.1,hs.2,and_self]

lemma laws (hc : f.Common) (hr : AxisChoice.Ready F X) (hj : h.Present l r j)
    (D₀ : C.Model w t L (i j)) :
    (limiting f C w t L j).Laws t D₀.limit := by
  apply (M.normalized P W A hj).laws D₀ _ (fun _ hρ => Record.solves f C j hj.2 hρ)
    (W.time_nn A hc hr hj.1)
  simp only [Record.time]
  exact W.time_limit A hc hr hj.1

end Magnitude
end Node
end Hierarchy.Family

end STLC3
