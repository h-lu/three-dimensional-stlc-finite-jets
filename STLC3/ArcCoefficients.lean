/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}


lemma ArcRate.fixed {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) :
    ArcRate (fun z => a z.1) (fun _ => 0) := by
  refine ⟨fun _ _ => ha.comp_of_eq (analytic_fst _) rfl,fun w _ => along_eq.mpr ?_⟩
  filter_upwards [tiny_limit.eventually ha.eventually_analyticAt] with s hs
  have he : AnalyticAt ℝ (fun z : Domain => a z.1) (s,w) := hs.comp_of_eq (analytic_fst _) rfl
  exact (fraction_deriv he).unique (hasDerivAt_const w (a s))

lemma ArcRate.sub (h : ArcRate f p) (k : ArcRate g q) :
    ArcRate (fun z => f z - g z) (fun w => p w - q w) := by
  refine ⟨fun _ hu => (h.an _ hu).fun_sub (k.an _ hu),?_⟩
  intro w hw
  rw [← h.rate w hw,← k.rate w hw]
  apply along_eq.mpr
  filter_upwards [(Sheet.fixed_limit w).eventually (h.an _ hw).eventually_analyticAt,
    (Sheet.fixed_limit w).eventually (k.an _ hw).eventually_analyticAt] with s hf hg
  exact (fraction_deriv (hf.fun_sub hg)).unique ((fraction_deriv hf).sub (fraction_deriv hg))

lemma ArcRate.factor (h : ArcRate f p) {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) :
    ArcRate (fun z => a z.1 * f z) (fun w => along tiny a*p w) :=
  ((ArcRate.fixed ha).product h).rename fun _ => by rw [zero_mul,zero_add]; rfl

def RegularValue (M : Value tiny) :=
  ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ along tiny f = M

lemma RegularValue.scalar (a : ℝ) : RegularValue (Scale.scalar tiny a) :=
  ⟨_,analyticAt_const,rfl⟩

lemma RegularValue.mul (h : RegularValue M) (g : RegularValue N) : RegularValue (M*N) := by
  obtain ⟨_,hf,rfl⟩ := h
  obtain ⟨_,hg,rfl⟩ := g
  exact ⟨_,hf.fun_mul hg,rfl⟩

lemma RegularValue.pow (h : RegularValue M) (n : ℕ) : RegularValue (M^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .scalar 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Taylor

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}


lemma Charged.regular_price {τ : Bool} (h : S.Charged P₀ i τ T) : RegularValue T := by
  have hx := (C.u_an i).comp_of_eq h.state h.origin
  have hy := (C.f_an i).comp_of_eq h.state h.origin
  have hz := (C.g_an i).comp_of_eq h.state h.origin
  have ha := (analytic_fst _).comp h.dual
  have hb := (analytic_fst _).comp ((analytic_snd _).comp h.dual)
  have hc := (analytic_snd _).comp ((analytic_snd _).comp h.dual)
  rw [← neg_neg T,← h.pay]
  exact ⟨_,(((hx.fun_mul ha).fun_add (hy.fun_mul hb)).fun_add (hz.fun_mul hc)).neg,rfl⟩

end Spot
end FastSector

end STLC3
