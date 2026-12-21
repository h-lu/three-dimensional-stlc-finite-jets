/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NamedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame.Preparation
variable {F : Frame} {E W : Field} {L : Axis} {o : Option ℕ} {n : ℕ}
    {x : ℝ → ℝ} {R : Value tiny}

/-- Only an upper order bound is required for the height coordinate. -/
def Vanishes (F : Frame) (W : Field) (L : Axis) (o : Option ℕ) : Prop :=
  match o with
  | none => ∀ᶠ t in 𝓝 (0:ℝ), L (W (t • F.ex)) = 0
  | some k => ∃ c, Leading k (fun t : ℝ => L (W (t • F.ex))) c

lemma Order.components (h : Order F W o) :
    Vanishes F W F.Y₁ o ∧ Vanishes F W F.Z o := by
  cases o with
  | none => exact ⟨h.mono fun _ he => he.1,h.mono fun _ he => he.2⟩
  | some k =>
    obtain ⟨c,b,_,hy,hz⟩ := h
    exact ⟨⟨c,hy⟩,⟨b,hz⟩⟩

lemma axis_derivative (he : E =ᶠ[𝓝 0] (fun _ => F.ex)) (hw : AnalyticAt ℝ W 0) (L : Axis) :
    deriv (fun t : ℝ => L (W (t • F.ex))) =ᶠ[𝓝 0]
      (fun t : ℝ => L (ad E W 1 (t • F.ex))) := by
  have ht : Tendsto (fun t : ℝ => t • F.ex) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).smul_const F.ex
  filter_upwards [ht.eventually hw.eventually_analyticAt,ht.eventually he.eventuallyEq_nhds]
    with t ha hh
  have hd := L.hasFDerivAt.comp_hasDerivAt t (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).smul_const F.ex))
  simp only [one_smul,Function.comp_def] at hd
  rw [hd.deriv,show 1 = 0+1 from rfl,ad_apply,ad_zero,hh.eq_of_nhds,hh.fderiv_eq,
    fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,sub_zero]

lemma Vanishes.next (h : Vanishes F W L o) (he : E =ᶠ[𝓝 0] (fun _ => F.ex))
    (hw : AnalyticAt ℝ W 0) : Vanishes F (ad E W 1) L (o.map Nat.pred) := by
  have hh := axis_derivative he hw L
  cases o with
  | none =>
    have h₀ : (fun t : ℝ => L (W (t • F.ex))) =ᶠ[𝓝 0] (fun _ => 0) := h
    filter_upwards [hh,h₀.eventuallyEq_nhds] with t ht hs
    rw [← ht,hs.deriv_eq,deriv_const]
  | some k =>
    obtain ⟨c,hc⟩ := h
    cases k with
    | zero => exact ⟨_,(Leading.of_analytic hc.analytic.deriv).congr hh⟩
    | succ k => exact ⟨_,hc.deriv.congr hh⟩

lemma Vanishes.estimate (h : Vanishes F W L o)
    (hx : Tendsto x (tiny : Filter ℝ) (𝓝 0)) (hb : along tiny x ≲ₐ R) :
    along tiny (fun s => L (W (x s • F.ex))) ≲ₐ AxisChoice.size o R := by
  cases o with
  | none =>
    have hz : along tiny (fun s => L (W (x s • F.ex))) = 0 :=
      along_eq.mpr (hx.eventually h)
    rw [hz]; exact no_size _
  | some k =>
    obtain ⟨c,hc⟩ := h
    exact (eval_size hc hx).trans (hb.pow k)

lemma size_pred (o : Option ℕ) (hr : R ≲ₐ 1) :
    R * AxisChoice.size (o.map Nat.pred) R ≲ₐ AxisChoice.size o R := by
  cases o with
  | none => simp [same]
  | some k =>
    cases k with
    | zero => simpa [AxisChoice.size] using hr
    | succ k => simp [AxisChoice.size,pow_succ',same]

lemma Vanishes.brackets (h : Vanishes F W L o) (he : E =ᶠ[𝓝 0] (fun _ => F.ex))
    (ha : AnalyticAt ℝ E 0) (hw : AnalyticAt ℝ W 0)
    (hx : Tendsto x (tiny : Filter ℝ) (𝓝 0)) (hb : along tiny x ≲ₐ R)
    (hr : R ≲ₐ 1) (n : ℕ) :
    R^n * along tiny (fun s => L (ad E W n (x s • F.ex))) ≲ₐ AxisChoice.size o R := by
  induction n generalizing o W with
  | zero =>
    rw [pow_zero,one_mul,ad_zero]
    exact h.estimate hx hb
  | succ n ih =>
    have hd := ih (h.next he hw) (ad_analytic ha hw 1)
    have eq : ad E W (n+1) = ad E (ad E W 1) n := Function.iterate_succ_apply _ _ _
    rw [eq,pow_succ',mul_assoc]
    exact (hd.mul_left R).trans (size_pred o hr)

end Transport.FlowWord

end STLC3
