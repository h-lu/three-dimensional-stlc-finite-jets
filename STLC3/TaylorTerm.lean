/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlaneWeight
public import STLC3.TimeTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
variable {f g : ℝ → ℝ} {k n : ℕ} {a c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def term (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => (ℝ → ℝ) → ℝ)
    (fun u => u 0) (fun _ next u => next (dslope u 0)) k f

@[simp] lemma term_zero (f : ℝ → ℝ) : term f 0 = f 0 := rfl
lemma term_succ (f : ℝ → ℝ) (k : ℕ) : term f (k+1) = term (dslope f 0) k := rfl

lemma split (f : ℝ → ℝ) (s : ℝ) : s * dslope f 0 s = f s - f 0 := by
  simpa using sub_smul_dslope f 0 s

lemma slope_congr (h : f =ᶠ[𝓝 0] g) : dslope f 0 =ᶠ[𝓝 0] dslope g 0 := by
  filter_upwards [h] with s hs
  by_cases hz : s = 0
  · rw [hz,dslope_same,dslope_same,h.deriv_eq]
  apply mul_left_cancel₀ hz
  rw [split,split,hs,h.eq_of_nhds]

lemma term_congr (h : f =ᶠ[𝓝 0] g) (k : ℕ) : term f k = term g k := by
  induction k generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ k ih => exact ih (slope_congr h)

lemma term_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (c : ℝ) (k : ℕ) :
    term (fun s => f s - c*g s) k = term f k - c*term g k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have he : dslope (fun s => f s - c*g s) 0 = fun s =>
        dslope f 0 s - c*dslope g 0 s := by
      funext s
      by_cases hz : s = 0
      · rw [hz,dslope_same,dslope_same,dslope_same]
        exact (hf.differentiableAt.hasDerivAt.sub (hg.differentiableAt.hasDerivAt.const_mul c)).deriv
      apply mul_left_cancel₀ hz
      rw [split,mul_sub s _ (c*_ ),split,mul_left_comm s c,split]
      ring
    rw [term_succ,he,ih (hf.dslope _) (hg.dslope _)]
    rfl

lemma leading_term (h : Leading k f a) : term f k = a := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g,_,rfl,he⟩ := h
    simpa using he.self_of_nhds
  | succ k ih =>
    have hz := h.at_zero (Nat.succ_pos _)
    obtain ⟨g,hg,rfl,he⟩ := h
    refine ih (f := dslope f 0) ⟨g,hg,rfl,?_⟩
    have hd : deriv f 0 = (0:ℝ)^k * g 0 := by
      apply (Division.quotient (f := f) ((analyticAt_id.fun_pow k).fun_mul hg) ?_).1
      filter_upwards [he] with s hs
      rw [hs,hz,sub_zero,pow_succ',smul_eq_mul,smul_eq_mul,mul_assoc,id_eq]
    filter_upwards [he] with s hs
    by_cases hs₀ : s = 0
    · rw [hs₀,dslope_same,hd,smul_eq_mul]
    apply mul_left_cancel₀ hs₀
    rw [split,hs,hz,sub_zero,pow_succ',smul_eq_mul,smul_eq_mul,mul_assoc]

lemma leading_of_terms (hf : AnalyticAt ℝ f 0) (h : ∀ n < k, term f n = 0) :
    Leading k f (term f k) := by
  induction k with
  | zero => exact ⟨f,hf,rfl,by simp⟩
  | succ k ih =>
    have hl := ih (fun n hn => h _ (hn.trans (Nat.lt_succ_self k)))
    rw [h k (Nat.lt_succ_self k)] at hl
    obtain ⟨a,ha⟩ := hl.upgrade
    rwa [leading_term ha]

end Taylor

end STLC3
