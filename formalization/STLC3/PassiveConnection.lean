/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassiveStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}


namespace Close
variable (h : S.Close D T)
include h

lemma symm : D.Close S T := by
  refine ⟨h.radial.symm,h.lateral.symm,fun R ht hs => ?_⟩
  have hd : D.mass ≲ₐ R := by
    by_contra hn
    have hp := smaller hn
    obtain ⟨hx,hy⟩ := h.row _ (ht.trans hp.weak) (same _)
    have ha := (S.xp_size.trans hs).faint hp
    have hb := (S.yp_size.trans hs).faint hp
    have he := (ha.sub hx).sum_small (hb.sub hy)
    rw [sub_sub_cancel,sub_sub_cancel] at he
    change D.mass ≪ₐ D.mass at he
    exact unit_of_ne (by intro hz; rw [hz] at hn; exact hn (no_size _)) he
  obtain ⟨hx,hy⟩ := h.row _ ht hd
  exact ⟨hx.reverse,hy.reverse⟩

lemma mass_equiv (ht : T ≲ₐ D.mass) : S.mass ∼ₐ D.mass := by
  obtain ⟨hx,hy⟩ := h.row _ ht (same _)
  rw [Equivalent,Spot.mass,Spot.mass,add_sub_add_comm]
  apply Faint.add
  · exact (weak (abs_abs_sub_abs_le _ _)).faint hx
  exact (weak (abs_abs_sub_abs_le _ _)).faint hy

lemma tight (ht : T ≲ₐ D.mass) : S.Close D 0 :=
  ⟨h.radial,h.lateral,fun _ _ hd => h.row _ (ht.trans hd) hd⟩

lemma heavy (ht : T ≪ₐ D.mass) : T ≪ₐ S.mass := ht.trans (h.mass_equiv ht.weak).lower

lemma coord (C : Lens V) (d : Label m × Bool) : C.unit d S ∼ₐ C.unit d D := by
  apply Equivalent.div _ (equivalent_self _)
  unfold Lens.timeScale
  split
  · exact h.radial
  exact h.lateral.div (h.radial.pow _)

end Close
end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}


lemma Links.close (h : D.Links E) (T : Value tiny) : (D.spot 1).Close (E.spot 0) T := by
  refine ⟨by rw [h.x],by rw [h.y],fun _ _ _ => ?_⟩
  rw [Spot.Xp,Spot.Xp,Spot.Yp,Spot.Yp,h.x,h.y,h.px,h.py,sub_self,sub_self]
  exact ⟨no_cost _,no_cost _⟩

end Leg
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
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

lemma Zone.passive (Z : h.Zone P l r) (A : f.Scene b α μ R k) (hj : h.Present l r j)
    (hs : Resting P (i j)) :
    (f.leg C j).Passive C (i j) f.baseCharge (f.slotCharge j) :=
  ⟨Z.move.active _ hj,Record.dual_rates C hj.2,Z.other _ hj hs,Z.move.level _ hj,
    fun _ hρ => Record.budget_small A C hj.2 hρ,fun _ hρ => (Z.point _ hj _ hρ).regular _⟩

end Node
end Hierarchy.Family

end STLC3
