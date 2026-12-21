/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroundVisit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

lemma along_ratio (hr : Q 0 = 0) (hx : F.P x ≠ 0) (he : Leading k (fun s => f s • Q s) x)
    (hw : Leading k (fun s => g s • Q s) y) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), g s • Q s = a s • (f s • Q s) := by
  obtain ⟨z,hz⟩ := apart_exists hx
  let L := dual F z x
  have hl : L x = 1 := dual_unit hz.symm
  obtain ⟨E,hE,h₀,h₁⟩ := he
  obtain ⟨W,hW,_,h₂⟩ := hw
  have hne : L (E 0) ≠ 0 := by rw [h₀,hl]; exact one_ne_zero
  refine ⟨fun s => L (W s)/L (E s),((L.analyticAt _).comp hW).fun_div
    ((L.analyticAt _).comp hE) hne,?_⟩
  filter_upwards [h₁,h₂,((L.analyticAt _).comp hE).continuousAt.eventually_ne hne]
    with s he hw hn
  change L (E s) ≠ 0 at hn
  by_cases hs : s = 0
  · simp [hs,hr]
  have h₃ := congrArg L he
  have h₄ := congrArg L hw
  simp only [map_smul,smul_eq_mul] at h₃ h₄
  have hq : L (Q s) ≠ 0 := right_ne_zero_of_mul (h₃.trans_ne (mul_ne_zero (pow_ne_zero _ hs) hn))
  rw [smul_smul]
  congr 1
  apply mul_right_cancel₀ hq
  rw [mul_assoc,h₃,h₄]
  field_simp

/-- W differs from a bounded analytic multiple of E on the arc by
a vector of at least the transverse order of E. -/
theorem Ordered.cancel (h : Ordered B D) :
    ∃ (a : ℝ → ℝ) (w : State), AnalyticAt ℝ a 0 ∧
      Leading B.l (fun s => X.velocity v (S.Q s) - a s • X.velocity u (S.Q s)) w := by
  rcases B.order.eq_or_lt with he|he
  · obtain ⟨y,hy⟩ := D.full.lower (he ▸ h.speed : B.l ≤ D.k)
    exact ⟨fun _ => 0,y,analyticAt_const,hy.congr (Eventually.of_forall fun _ => by simp)⟩
  have h₁ : Leading B.k (fun s => B.a s • radial S.Q s) B.e := by
    have hx := B.full.sub (B.lead.mono he)
    rw [sub_zero] at hx
    exact hx.congr (Eventually.of_forall fun _ => by simp [ArcFlow.residual])
  obtain ⟨y,hy⟩ := D.full.lower h.speed
  have h₂ : Leading B.k (fun s => D.a s • radial S.Q s) y := by
    have hx := hy.sub (D.lead.mono (he.trans_le h.residual))
    rw [sub_zero] at hx
    exact hx.congr (Eventually.of_forall fun _ => by simp [ArcFlow.residual])
  obtain ⟨a,ha,hh⟩ := along_ratio (radial_zero _) B.moving h₁ h₂
  obtain ⟨r,hr⟩ := D.lead.lower h.residual
  have ht' : Leading B.l (fun s => a s • ArcFlow.residual S.Q (X.velocity u) B.a s)
      (a 0 • B.r) := by simpa only [zero_add] using (Leading.of_analytic ha).smul B.lead
  have ht := hr.sub ht'
  refine ⟨a,_,ha,ht.congr ?_⟩
  filter_upwards [hh] with s hs
  unfold ArcFlow.residual
  rw [hs,smul_sub]
  abel

end Coupled
end STLC3
