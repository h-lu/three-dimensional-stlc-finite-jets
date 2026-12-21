/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CurveBarrier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {k n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ → E} {g : ℝ → H} {v : E} {w : H}

lemma Leading.prod (hf : Leading k f v) (hg : Leading k g w) :
    Leading k (fun s => (f s,g s)) (v,w) := by
  obtain ⟨a,ha,rfl,he⟩ := hf
  obtain ⟨b,hb,rfl,hd⟩ := hg
  refine ⟨_,ha.prod hb,rfl,?_⟩
  filter_upwards [he,hd] with s hs hs'
  rw [hs,hs']
  rfl

lemma Leading.lower (hf : Leading k f v) (hle : n ≤ k) : ∃ a, Leading n f a := by
  rcases hle.eq_or_lt with rfl|h
  · exact ⟨_,hf⟩
  · exact ⟨_,hf.mono h⟩

namespace Curve
variable {P L : Axis} {V : Field} {G : Curve P} {c : State}

def moment (k : ℕ) (x : ℝ) := x^(k+1)

lemma moment_analytic (k : ℕ) : AnalyticAt ℝ (moment k) 0 :=
  analyticAt_id.fun_pow _

@[simp] lemma moment_zero (k : ℕ) : moment k 0 = 0 := by simp [moment]

lemma moment_speed (G : Curve P) (k : ℕ) (h : AnalyticAt ℝ V 0) :
    Leading k (fun x => deriv (moment k) x * P (V (G.q x))) ((k+1:ℝ)*P (V 0)) := by
  have hf := (P.analyticAt _).comp ((show AnalyticAt ℝ V (G.q 0) by rwa [G.zero]).comp G.analytic)
  have he := (Leading.pow k ((k:ℝ)+1)).smul (Leading.of_analytic hf)
  rw [add_zero,Function.comp_apply,Function.comp_apply,G.zero,smul_eq_mul] at he
  apply he.congr
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [show deriv (moment k) x = ((k+1:ℕ):ℝ) * x^(k+1-1) from (hasDerivAt_pow (k+1) x).deriv]
    simp [smul_eq_mul]

lemma estimate_pair {a : ℝ → ℝ} {r : ℝ}
    (hb : Leading n (G.b V) c) (hs : Leading n (fun x => deriv a x * P (V (G.q x))) r)
    (hp : 0 < L c) (hn : 0 < L ((-1:ℝ)^n • c)) : G.Estimate L a V :=
  ConeBound.strict (L := functional L) (hb.prod hs) hp hn a

lemma estimate_strict (h : AnalyticAt ℝ V 0)
    (hb : Leading n (G.b V) c) (hle : n ≤ k)
    (hp : 0 < L c) (hn : 0 < L ((-1:ℝ)^n • c)) : G.Estimate L (moment k) V := by
  obtain ⟨_,hs⟩ := (G.moment_speed k h).lower hle
  exact estimate_pair hb hs hp hn

lemma estimate_small (h : AnalyticAt ℝ V 0) (hs : P (V 0) = 0)
    (hb : Leading k (G.b V) 0) : G.Estimate L (moment k) V := by
  have hh := G.moment_speed k h
  rw [hs,mul_zero] at hh
  have hd : Leading k (G.tangentPair (moment k) V) 0 := hb.prod hh
  obtain ⟨_,he⟩ := hd.upgrade
  obtain ⟨C,hC,hb'⟩ := he.bound
  exact ConeBound.small hC.le (by simpa only [moment,Real.norm_eq_abs,abs_pow] using hb')

lemma estimate_infinite (hb : Leading n (G.b V) c)
    (hp : 0 < L c) (hn : 0 < L ((-1:ℝ)^n • c)) : G.Estimate L (fun _ => 0) V := by
  apply estimate_pair (r := 0) hb _ hp hn
  simpa using Leading.zero (E := ℝ) n

lemma estimate_vanish (h : ∀ᶠ x in 𝓝 (0:ℝ), G.b V x = 0) : G.Estimate L (fun _ => 0) V := by
  apply ConeBound.zero
  filter_upwards [h] with x hx
  simp [tangentPair,hx]

end Curve
end STLC3
