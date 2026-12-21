/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : ℝ × ℝ → ℝ} {Ξ : Finset Power}

namespace Monom
open PlaneWeight
variable {p : ℝ × ℝ} {A B c₀ d : ℝ} {G : Block → ℝ}


lemma power_rate (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (x+t*x)^k) ((k:ℝ)*x^k) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).const_add 1).pow k).mul_const (x^k)
  simp only [add_zero,one_pow,mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with t
  rw [Pi.pow_apply,← mul_pow,add_mul,one_mul]

lemma Principal.radial (h : Principal w f a c₀) :
    Principal w (dx f) a (a.1*c₀) := by
  obtain ⟨G,hG⟩ := h
  refine ⟨_,hG.derivative (θ := fun p => (p.1,0)) (fun _ =>
    (analytic_fst _).prod analyticAt_const) ?_ (dx_an hG.source) (fun _ => rfl) ?_⟩
  · intro z t
    ext <;> simp [stretch]
    ring
  intro p _
  have ht := ((power_rate a.1 p.1).mul_const (p.2^a.2)).const_mul c₀
  simp only [model,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_zero,add_zero]
  convert ht using 1
  ring

lemma Principal.transverse (h : Principal w f a c₀) :
    Principal w (dy f) a (a.2*c₀) := by
  obtain ⟨G,hG⟩ := h
  refine ⟨_,hG.derivative (θ := fun p => (0,p.2)) (fun _ =>
    analyticAt_const.prod (analytic_snd _)) ?_ (dy_an hG.source) (fun _ => rfl) ?_⟩
  · intro z t
    ext <;> simp [stretch]
    ring
  intro p _
  have ht := ((power_rate a.2 p.2).const_mul (p.1^a.1)).const_mul c₀
  simp only [model,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_zero,add_zero]
  convert ht using 1
  ring

end Monom
end FastSector

end STLC3
