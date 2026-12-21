/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowChallenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

variable {φ : ℝ → ℝ}
namespace Challenge
variable (h : D.Challenge v C Q)
include h


lemma tends : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
  simpa only [h.start] using! h.arc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma parameter (hr : Reindex (D.Y.A ∘ Q) φ) :
    ∃ A H, one.known A ∧ Tendsto A (𝓝[>] 0) (𝓝 0) ∧ FiniteGerm H ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), |H t| ≤ C) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), A (D.Y.A (Q s)) = D.Y.T (Q s) ∧
        Singular.height H (D.Y.A (Q s)) = D.Y.Z (Q s) := by
  let A := D.Y.T ∘ Q ∘ φ
  let H := fun t => D.Y.Z (Q (φ t))/t
  have hx := (D.Y.time.continuousAt.tendsto.comp h.tends).comp hr.near
  rw [D.Y.base.1] at hx
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), |H t| ≤ C := by
    filter_upwards [hr.near.eventually h.bound,hr.hit,self_mem_nhdsWithin] with t hs he ht
    simp only [Function.comp_apply] at he
    rw [he] at hs
    rwa [show H t = D.Y.Z (Q (φ t))/t from rfl,abs_div,abs_of_pos (show 0 < t from ht),
      div_le_iff₀ (show 0 < t from ht)]
  have hf : FiniteGerm H := FiniteGerm.of_bound
    (one.div (hr.pull (D.Y.height.comp_of_eq h.arc h.start)) identity) hh
  refine ⟨A,H,hr.pull (D.Y.time.comp_of_eq h.arc h.start),hx,hf,hh,?_⟩
  filter_upwards [hr.back,h.time.positive] with s hs ht
  simp only [Function.comp_apply] at hs ht
  simp only [A,H,Function.comp_apply,hs,Singular.height,mul_div_cancel₀ _ ht.ne',and_self]

omit h in
lemma axis_rate (hd : Dial T) (ha : one.known A)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), A (T s) = Z s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial A (T s) / T s * radial T s = radial Z s := by
  filter_upwards [right_open he,hd.tends.eventually (regular.scalar ha),hd.positive,
    hd.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs hv hp ht
  have hu : A ∘ T =ᶠ[𝓝 s] Z := hs
  have hh := ((hv.differentiableAt.hasDerivAt.comp s
    ht.differentiableAt.hasDerivAt).congr_of_eventuallyEq hu.symm).deriv
  rw [radial,radial,radial,hh,smul_eq_mul,smul_eq_mul,mul_div_cancel_left₀ _ hp.ne',
    smul_eq_mul,mul_left_comm]

lemma rescale (ha : one.known A) (hf : FiniteGerm H)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), A (D.Y.A (Q s)) = D.Y.T (Q s) ∧
        Singular.height H (D.Y.A (Q s)) = D.Y.Z (Q s)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), let t := D.Y.A (Q s)
      let r := radial (D.Y.A ∘ Q) s
      D.target A H t = Q s ∧
      D.jacobian Q (X.velocity v) s = D.drive v A H t * r ∧
      D.minor Q (X.velocity v) s = D.skew v A H t * r ∧
      D.surplus Q (X.velocity v) s = D.margin v A H t := by
  have hx := axis_rate (Z := D.Y.T ∘ Q) h.time ha (he.mono fun _ h => h.1)
  have hz := h.time.slope (Z := D.Y.Z ∘ Q) hf (he.mono fun _ h => h.2)
  filter_upwards [he,h.tends.eventually D.inv.reverse,hx,hz,h.time.radial_pos]
    with s he hi hx hz hp
  have hi' : D.I (report A H (D.Y.A (Q s))) = Q s := by
    rw [report,he.1,he.2]
    exact hi
  simp only [jacobian,minor,surplus,advantage,drive,skew,margin,defect,← hx,← hz,
    across,climb,longitudinal,Function.comp_apply,hi']
  refine ⟨hi',by ring,by ring,?_⟩
  rw [div_eq_iff hp.ne']
  simp only [report]
  ring


theorem contest :
    ∃ A H, D.Contest v C A H ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), D.target A H (D.Y.A (Q s)) = Q s ∧
        D.surplus Q (X.velocity v) s = D.margin v A H (D.Y.A (Q s)) := by
  obtain ⟨φ,hφ⟩ := h.time.reindex
  obtain ⟨A,H,ha,ht,hf,hb,he⟩ := h.parameter hφ
  have hs := h.rescale ha hf he
  obtain ⟨M,hm⟩ := h.ratio
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D.drive v A H t ∧ 0 < D.margin v A H t ∧
      |D.skew v A H t| ≤ M*|D.drive v A H t| := by
    filter_upwards [hφ.hit,hφ.near.eventually hs,hφ.near.eventually hm,
      hφ.near.eventually h.forward,hφ.near.eventually h.drop,hφ.near.eventually h.time.radial_pos]
      with t hh hs hm hu hv hp
    simp only [Function.comp_apply] at hh
    rw [hs.2.1,hh] at hu
    rw [hs.2.2.2,hh] at hv
    rw [hs.2.2.1,hs.2.1,hh,abs_mul,abs_mul,abs_of_pos hp,← mul_assoc] at hm
    exact ⟨pos_of_mul_pos_left hu hp.le,hv,le_of_mul_le_mul_right hm hp⟩
  exact ⟨A,H,⟨ha,ht,hf,hb,hw.mono fun _ h => h.1,hw.mono fun _ h => h.2.1,
    M,hw.mono fun _ h => h.2.2⟩,hs.mono fun _ h => ⟨h.1,h.2.2.2⟩⟩

end Challenge
end Channel
end MonotoneChart
end STLC3
