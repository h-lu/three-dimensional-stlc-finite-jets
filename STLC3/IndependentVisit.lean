/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnConflict
public import STLC3.IndependentExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

open MonotoneChart
variable {w : f.Visit} {l r : Label m}

lemma offset (hn : w.Negative (X.vertex l)) (hm : F.P (X.vertex l 0) ≠ 0) :
    Nonempty (Offset F X l w.raised b) := by
  obtain ⟨L⟩ := w.arc A.actual A.pos A.width A.groups
  obtain ⟨t,ha,ht,he⟩ := match_exists w.raised_analytic w.raised_zero hm
  obtain ⟨k,u,hk,hu,hl⟩ := hn.offset_order L A.actual ha ht
  have hd : α ≤ 2*b := A.penalty.trans (le_mul_of_one_le_left b.coe_nonneg one_le_two)
  obtain ⟨hz,_⟩ := hn.match_height A.actual A.width hd ha ht hk hl
  have hv : F.P u ≠ 0 := by
    intro hv
    rw [hv,norm_zero,mul_zero,abs_nonpos_iff] at hz
    have hh := F.point_coord u
    rw [hv,hz] at hh
    exact hu (hh.symm.trans (map_zero F.symm))
  have ho : along F (F.P (X.vertex l 0)) u = 0 :=
    (hl.clm (A := fun _ => along F (F.P (X.vertex l 0))) analyticAt_const).unique
      ((Leading.zero k).congr (EventuallyEq.symm he))
  exact ⟨⟨w.raised_analytic,w.raised_zero,t,ha,ht,k,hk,u,hl,hv,ho,hz⟩⟩

lemma adverse (h : w.Conflict (X.vertex l) (X.vertex r)) :
    Adverse F X l r w.raised w.normal := by
  obtain ⟨_,_,hl⟩ := h.left.raised A.actual (X.velocity_analytic (corner l))
  obtain ⟨_,_,hr⟩ := h.right.raised A.actual (X.velocity_analytic (corner r))
  refine ⟨w.raised_analytic,w.raised_zero,w.normal_analytic.continuousAt,
    by simp [w.normal_zero,Frame.normal],?_⟩
  filter_upwards [w.normal_tangent A.actual,hl,hr] with s hs h₁ h₂
  exact ⟨hs,neg_pos.mp h₁.2.2,neg_pos.mp h₂.2.2⟩

lemma opposed (h : w.Conflict (X.vertex l) (X.vertex r))
    (hl : F.P (X.vertex l 0) ≠ 0) (hr : F.P (X.vertex r 0) ≠ 0) :
    Opposed F X l r w.raised b := by
  refine ⟨⟨_,A.adverse h⟩,A.offset h.left hl,A.offset h.right hr,?_⟩
  filter_upwards [w.projected,h.opposite] with s hs hh
  rwa [Visit.liftCross,Visit.liftCross,hs.2] at hh

lemma excluded {p : (ℝ → State) → Prop} (hc : A.Carries T S U)
    (he : ∀ a d : ℝ, ∀ Q, p Q →
      (∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S T, 0 < F.gain a x (Q s)) ∨
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ U T, 0 < F.gain d (Q s) x) (w : f.Visit) : ¬p w.raised := by
  intro hp
  have hb := w.both A.actual A.width
  rcases he (2*b) α _ hp with hh|hh
  · obtain ⟨s,hs,x,hx,hg⟩ := (hb.and hh).exists
    exact hg.not_ge (hs.1 (x,0) (hc.2.2.1 ⟨hx,rfl⟩))
  obtain ⟨s,hs,x,hx,hg⟩ := (hb.and hh).exists
  exact hg.not_ge (hs.2 (x,0) (hc.2.2.2 ⟨hx,rfl⟩))

end Scene
end Hierarchy.Family
end STLC3
