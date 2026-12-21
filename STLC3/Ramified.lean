/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadiusPrepare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

namespace Radius

variable {K : Base l}

open RayHeight

lemma powers {d : ℕ} (hd : 0 < d) :
    Tendsto (fun s => s^d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_pow hd.ne'] using ht.pow d,
    eventually_mem_nhdsWithin.mono fun x hx => show 0 < x^d from pow_pos (show 0 < x from hx) _⟩

lemma power_value (q : ℚ) {r : ℝ} (hr : 0 < r) (d : ℕ) :
    (r^(d*q.den)) ^ (q:ℝ) = r^((d:ℤ)*q.num) := by
  have hn := q.den_pos
  rw [← Real.rpow_natCast_mul hr.le,← Real.rpow_intCast]
  congr 1
  rw [Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

def Ramified (K : Base l) (f : α × ℝ → ℝ) (d : ℕ) (k : ℤ) :=
  0 < d ∧ ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (_ : FiniteDimensional ℝ P) (p : α → P) (F : P × ℝ → ℝ),
      K.Tuple p ∧ Func F ∧ ∀ᶠ x in l, AnalyticAt ℝ F (p x,0) ∧ F (p x,0) ≠ 0 ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), f (x,s^d) = s^k * F (p x,s)

variable {f : α × ℝ → ℝ} {d : ℕ} {q : ℚ}

theorem Prepared.ramify (hd : 0 < d) (h : Prepared K f d q) :
    Ramified K f (d*q.den) ((d:ℤ)*q.num) := by
  obtain ⟨P,_,_,_,p,F,a,b,hp,ha,hb,hF,hh⟩ := h
  let G := fun z : (P × ℝ × ℝ) × ℝ => z.1.2.1 * F (z.1.1,z.1.2.2 * z.2^q.den,0)
  have hG : Func G := by
    have h₁ := Func.fst (E := P × ℝ × ℝ) (F := ℝ)
    have h₂ := Func.snd.comp h₁
    have h₃ := Func.snd.comp h₂
    have hs := Func.snd (E := P × ℝ × ℝ) (F := ℝ)
    exact (Func.fst.comp h₂).mul (hF.comp ((Func.fst.comp h₁).prod
      ((h₃.mul (hs.pow q.den)).prod (Func.const 0))))
  have hn := q.den_pos
  refine ⟨Nat.mul_pos hd hn,P × ℝ × ℝ,inferInstance,inferInstance,inferInstance,
    _,G,hp.prod ((K.tuple_scalar ha).prod (K.tuple_scalar hb)),hG,?_⟩
  filter_upwards [hh] with x hx
  obtain ⟨ha',hf,hf',he⟩ := hx
  refine ⟨?_,?_,?_⟩
  · have h₁ := analytic_fst ((p x,a x,b x),(0:ℝ))
    have h₂ := (analytic_snd _).comp h₁
    have h₃ := (analytic_snd _).comp h₂
    have hg := ((analytic_fst _).comp h₁).prod
      ((h₃.fun_mul ((analytic_snd _).fun_pow q.den)).prod (analyticAt_const (v := (0:ℝ))))
    exact ((analytic_fst _).comp h₂).fun_mul
      (hf.comp_of_eq hg (by simp [zero_pow hn.ne']))
  · simp only [G,zero_pow hn.ne',mul_zero]
    exact mul_ne_zero ha'.ne' hf'
  filter_upwards [(powers (Nat.mul_pos hd hn)).eventually he,
    self_mem_nhdsWithin] with s hs hs'
  change 0 < s at hs'
  have hroot : root d (s^(d*q.den)) = s^q.den := by
    rw [Nat.mul_comm,pow_mul,pow_root hd (pow_nonneg hs'.le _)]
  dsimp only [G]
  rw [hs,power_value q hs',hroot]
  ring

theorem ramified (hf : (field K).known f) :
    (∀ᶠ z in near l, f z = 0) ∨ ∃ d k, Ramified K f d k := by
  rcases prepare hf with h₀|⟨_,hd,_,h⟩
  · exact Or.inl h₀
  exact Or.inr ⟨_,_,h.ramify hd⟩

end Radius
end Tame
end STLC3
