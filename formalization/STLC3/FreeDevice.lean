/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Formula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

namespace Profile
open STLC3.System.Cut

variable {f g : ι → E × ℝ → ℝ} {s u : UnitTime} {b' t : ℝ}

namespace Formula

variable {D : Formula E ι} {hv : ∀ i, InCube (v i)} {w : E × ℝ × ℝ}
    {L : Axis} {μ : ℝ} {K : Kit X Z}

/-- The clock, independent coefficient, and both endpoints can vary
freely. The sign of the duration is handled by the choice of system. -/
def freed (D : Formula E ι) : Device ((E × ℝ × ℝ) × ℝ × ℝ) ι where
  box := (D.box ×ˢ UnitTime ×ˢ UnitTime) ×ˢ UnitTime ×ˢ UnitTime
  compact := (D.compact.prod (isCompact_Icc.prod isCompact_Icc)).prod
    (isCompact_Icc.prod isCompact_Icc)
  tame := by
    have hi := tame_interval 0 1
    have hp : Rel (· ∈ UnitTime ×ˢ UnitTime) :=
      (hi.comp Func.fst).and (hi.comp Func.snd)
    exact (((D.tame.comp Func.fst).and (hp.comp Func.snd)).comp Func.fst).and (hp.comp Func.snd)
  fixed := fun q => free (zoom D.left) (zoom D.right) q.1 q.2.1 q.2.2
  scaled := fun _ => 0
  regular := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := D.regular _ hq.1.1
    let s : UnitTime := ⟨_,hq.1.2.1⟩
    let u : UnitTime := ⟨_,hq.1.2.2⟩
    exact ⟨free_analytic (h₁.zoom s u) (h₂.zoom s u) (analytic_fst q)
      ((analytic_fst _).comp (analytic_snd q)) ((analytic_snd _).comp (analytic_snd q)),
      analyticAt_const⟩
  positive := by
    intro q hq
    exact ⟨free_nonnegative hq.2.1.1 hq.2.2.1,fun _ _ => le_rfl⟩
  zero := by
    obtain ⟨p,hp⟩ := D.nonempty
    have h : (0:ℝ) ∈ UnitTime := left_mem_Icc.mpr zero_le_one
    exact ⟨((p,0,0),0,0),⟨⟨hp,h,h⟩,h,h⟩,zero_smul _ _,rfl⟩

lemma flat (D : Formula E ι) : D.freed.Flat := fun _ _ => rfl

lemma freed_run (hv : ∀ i, InCube (v i)) (X : System m) (hp : p ∈ D.box)
    (hb : b' ∈ UnitTime) (ht : 0 < t) (hl : l ∈ Icc 0 t)
    (s u : UnitTime) (x : State) :
    D.freed.relation hv X (t,x,endpoint hv X
      (free (zoom D.left) (zoom D.right) (p,s.val,u.val) b' l,x)) := by
  let q := ((p,s.val,u.val),b',l/t)
  have hq : q ∈ D.freed.box := ⟨⟨hp,s.property,u.property⟩,hb,div_nonneg hl.1 ht.le,
    (div_le_one ht).mpr hl.2⟩
  refine ⟨q,hq,?_⟩
  change D.freed.run hv X q t x = _
  rw [Device.run_flat D.flat hq]
  simp only [freed,q,free,smul_smul,mul_div_cancel₀ _ ht.ne']

lemma stored (hw : w ∈ D.capped.box) (hx : ‖x‖ ≤ 1) : w.2.2^2*‖x‖ ∈ UnitTime := by
  have h := pow_le_one₀ (abs_nonneg w.2.2) (abs_le.mpr hw.2.2) (n := 2)
  rw [sq_abs] at h
  exact ⟨by positivity,(mul_le_of_le_one_left (norm_nonneg _) h).trans hx⟩

lemma leg_time (hw : w ∈ D.capped.box) (hl : l ∈ Icc 0 t) (h : s.val ≤ u.val) :
    l*w.2.1*(u.val-s.val) ∈ Icc 0 t := by
  have h₁ := mul_nonneg hl.1 hw.2.1.1
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h),
    (mul_le_of_le_one_right h₁ ((sub_le_self _ s.property.1).trans u.property.2)).trans
      ((mul_le_of_le_one_right hl.1 hw.2.1.2).trans hl.2)⟩

lemma cut_forward (hv : ∀ i, InCube (v i)) (X : System m) (hw : w ∈ D.capped.box)
    (hx : ‖x‖ ≤ 1) (ht : 0 < t) (hl : l ∈ Icc 0 t) (h : s.val ≤ u.val) (y : State) :
    D.freed.relation hv X (t,y,endpoint hv X (cut (D.capped.weight w l x) s u,y)) := by
  obtain ⟨h₁,h₂⟩ := D.regular _ hw.1
  rw [cap_eq,zoom_eq h₁ h₂]
  exact freed_run hv X hw.1 (stored hw hx) ht (leg_time hw hl h) _ _ _

lemma cut_backward (hv : ∀ i, InCube (v i)) (X : System m) (hw : w ∈ D.capped.box)
    (hx : ‖x‖ ≤ 1) (ht : 0 < t) (hl : l ∈ Icc 0 t) (h : s.val ≤ u.val) (y : State) :
    D.freed.relation hv X (t,y,endpoint hv X (-cut (D.capped.weight w l x) u s,y)) := by
  obtain ⟨h₁,h₂⟩ := D.regular _ hw.1
  rw [cap_eq,zoom_eq h₁ h₂]
  rw [show l*w.2.1*(s.val-u.val) = -(l*w.2.1*(u.val-s.val)) by ring]
  simp only [free,neg_smul,neg_neg]
  exact freed_run hv X hw.1 (stored hw hx) ht (leg_time hw hl h) _ _ _

end Formula
end Profile
end Motion
end STLC3
