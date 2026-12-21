/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairGap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε : ℝ}

/-- Uniformize a one-variable estimate that holds for every choice
of offset, including discontinuous choices. -/
lemma uniform_choice {α β : Type*} [Nonempty β] {l : Filter α} {P Q : α → β → Prop}
    (h : ∀ g : α → β, (∀ᶠ a in l, P a (g a)) → ∀ᶠ a in l, Q a (g a))
    (he : ∀ᶠ a in l, ∃ b, P a b) :
    ∀ᶠ a in l, ∀ b, P a b → Q a b := by
  classical
  have hc (a : α) : ∃ b, ((∃ b, P a b) → P a b) ∧ (Q a b → ∀ b, P a b → Q a b) := by
    by_cases hu : ∀ b, P a b → Q a b
    · by_cases hp : ∃ b, P a b
      · exact ⟨_,fun _ => hp.choose_spec,fun _ => hu⟩
      exact ⟨Classical.arbitrary _,fun e => (hp e).elim,fun _ => hu⟩
    push Not at hu
    obtain ⟨b,hb,hb'⟩ := hu
    exact ⟨b,fun _ => hb,fun e => (hb' e).elim⟩
  choose g hg using hc
  exact (h g (he.mono fun a ha => (hg a).1 ha)).mono fun a ha => (hg a).2 ha

def Taylor (f : ℝ → ℝ) :=
  ∀ g : ℝ → ℝ, Tendsto (fun r => -g r/r) (𝓝[>] (0:ℝ)) (𝓝 0) → RayTaylor f g

lemma Taylor.uniform (h : Taylor f) (k : ℕ) (hC : 0 < C) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u| ≤ C*r^(k+2) →
      r*|f (r+u)-f r-deriv f r*u| ≤ u^2 := by
  apply uniform_choice
  · intro g hg
    have ht : Tendsto (fun r => -g r/r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      have hx : Tendsto (fun r : ℝ => C*r^(k+1)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((powers (Nat.succ_pos k)).mono_right nhdsWithin_le_nhds).const_mul C
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hx
      filter_upwards [hg,self_mem_nhdsWithin] with r hh hr
      rw [abs_div,abs_neg,abs_of_pos hr,div_le_iff₀ hr,mul_assoc,← pow_succ]
      exact hh
    simpa using (h g ht 1 one_pos).mono fun _ hh => hh.2
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨0,by rw [abs_zero]; exact (mul_pos hC (pow_pos hr _)).le⟩

lemma taylor_upper (H : ContactSequence A) (n : ℕ) : Taylor (H.U n) :=
  fun _ h => H.taylor_U n h

lemma taylor_lower (H : ContactSequence A) (n : ℕ) : Taylor (H.D n) := by
  intro g hg
  have hp : RayTaylor (H.P n) g := by
    induction n with
    | zero =>
      rw [H.start]
      intro ε hε
      exact Eventually.of_forall fun _ => ⟨differentiableAt_const _, by
        simp only [deriv_const,zero_mul,sub_zero,abs_zero,mul_zero]
        positivity⟩
    | succ i ih => rw [H.step]; exact ih.add (tay_power (H.gt i) _ hg)
  exact hp.add (tay_power (H.gt n) _ hg)

lemma Taylor.smooth (h : Taylor f) : ∀ᶠ r in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f r := by
  have ht : Tendsto (fun r : ℝ => -(0:ℝ)/r) (𝓝[>] 0) (𝓝 0) := by
    simp
  exact (h (fun _ => 0) ht 1 one_pos).mono fun _ hh => hh.1

lemma slope_gap (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), |deriv (H.U n) r-deriv (H.D n) r| ≤ r^k := by
  filter_upwards [(H.grows ha hc).eventually (eventually_gt_atTop ((k:ℝ)+1))] with n hn
  have he : (H.U n - H.D n) = fun r : ℝ => 2*r^(H.k n:ℝ) := funext (H.gap n)
  filter_upwards [(taylor_upper H n).smooth,(taylor_lower H n).smooth,
    power_lt (show (k:ℝ) < (H.k n:ℝ)-1 by linarith only [hn]) |2*(H.k n:ℝ)|,
    self_mem_nhdsWithin] with r hu hd hh hr
  have h := (Real.hasDerivAt_rpow_const (p := (H.k n:ℝ)) (Or.inl (ne_of_gt hr))).const_mul 2
  rw [← deriv_sub hu hd,he,h.deriv,← mul_assoc,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _)]
  rw [Real.rpow_natCast] at hh
  exact hh.le


end Cut
end System
end STLC3
