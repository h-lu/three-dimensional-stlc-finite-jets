/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

/-- Joint contact order of the two axes in the common longitudinal
coordinate. The coefficient e may vanish. -/
structure Contact (D : Channel F X i) (V : Channel F X j) (k : ℕ) (c e : ℝ) : Prop where
  twin : Twin D V
  pos : 0 < k
  rise : 0 < c
  sum : Leading (k+1) (total D V ∘ D.core) c
  height : Leading (k+1) (gap D V ∘ D.core) e

lemma Witness.contact (w : Witness D V C Q) (h : Twin D V) :
    ∃ k c e, Contact D V k c e := by
  have ht := (total_analytic D V).comp_of_eq D.core_analytic D.core_zero
  have hg := (gap_analytic D V).comp_of_eq D.core_analytic D.core_zero
  obtain ⟨k,c,hc,hl⟩ := Param.positive_lead ht ((w.core h).mono fun _ hx => hx.1)
  have hz : (total D V ∘ D.core) 0 = 0 :=
    by simp [total,D.Y.base.2.1,V.Y.base.2.1]
  have hn := hl.positive_degree hc.ne' hz
  obtain ⟨e,he,_⟩ := hl.dominated (C := 2*C+1) hg (by
    filter_upwards [w.core h] with x hx
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2)
  cases k with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ k =>
    refine ⟨k,c,e,h,?_,hc,hl,he⟩
    by_contra! hk
    have h₁ := (total_analytic D V).differentiableAt.hasFDerivAt
    rw [h.total_slow] at h₁
    have h₂ : HasFDerivAt (total D V) (0:Axis) (D.core 0) := by rw [D.core_zero]; exact h₁
    have hd : HasDerivAt (total D V ∘ D.core) 0 0 :=
      h₂.comp_hasDerivAt _ D.core_analytic.differentiableAt.hasDerivAt
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact hc.ne' (hl.unique (Leading.of_deriv ht hz hd))

namespace Contact
variable (H : Contact D V k c e)
include H

lemma across : Leading (k+1) (V.Y.A ∘ D.core) c ∧ Leading (k+1) (V.Y.Z ∘ D.core) (-e) := by
  constructor
  · apply H.sum.congr
    filter_upwards [D.core_coords] with x hx
    simp only [Function.comp_apply,total,hx.2.1,zero_add]
  apply H.height.neg.congr
  filter_upwards [D.core_coords] with x hx
  simp only [Function.comp_apply,gap,hx.2.2,zero_sub,neg_neg]

lemma separation : ∃ u, Leading (k+1) (fun x => D.core x - V.core x) u := by
  have ht : Leading (k+1) (fun x => V.Y.T (D.core x) - x) 0 := by
    apply (Leading.zero _).congr
    filter_upwards [D.core_coords] with x hx
    rw [← H.twin.same,hx.1,sub_self]
  let b := fun x : ℝ => (x,(0:ℝ),(0:ℝ))
  have hb : AnalyticAt ℝ b 0 := analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  have ha := V.Y.analytic.comp_of_eq D.core_analytic D.core_zero
  have hz : (V.Y.read ∘ D.core) 0 = 0 := by simp
  have he : Leading (k+1) (fun x => (V.Y.read ∘ D.core) x - b x) (0,c,-e) := by
    apply (ht.prod (H.across.1.prod H.across.2)).congr
    filter_upwards with x
    simp [b,Coordinates.read]
  refine ⟨_,(he.difference V.inv.regular ha hb hz rfl).congr ?_⟩
  filter_upwards [D.core_limit.eventually V.inv.reverse] with x hx
  simp only [Function.comp_apply,hx]
  rfl

end Contact
end Twin
end MonotoneChart
end STLC3
