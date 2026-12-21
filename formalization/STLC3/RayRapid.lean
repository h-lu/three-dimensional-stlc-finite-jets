/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Ray

variable {m : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {R : ℝ} {q : ℝ → State}

/-- Passing to the nth root of the radii loses at most the fixed
factor n in the relative step. This includes inner radius zero. -/
lemma radius_drop {n : ℕ} (hn : 0 < n) {s δ : ℝ} (hs : 0 < s) (hδ : δ ∈ Ioc 0 1) :
    ∃ v ∈ Ico 0 s, v^n = (1-δ)*s^n ∧ s*δ ≤ n*(s-v) := by
  let y := (1-δ)^((n:ℝ)⁻¹)
  have hy : 0 ≤ y := Real.rpow_nonneg (sub_nonneg.mpr hδ.2) _
  have he : y^n = 1-δ := Real.rpow_inv_natCast_pow (sub_nonneg.mpr hδ.2) hn.ne'
  have h₁ : y < 1 := by
    by_contra! hh
    have hx := one_le_pow₀ hh (n := n)
    linarith [hδ.1]
  refine ⟨y*s,⟨mul_nonneg hy hs.le,mul_lt_of_lt_one_left hs h₁⟩,by rw [mul_pow,he],?_⟩
  have hh := one_add_mul_le_pow (show -2 ≤ y-1 by linarith) n
  rw [show 1+(y-1) = y by ring,he] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hs.le]

def Hit (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (q : ℝ → State)
    (r ε d : ℝ) :=
  0 < r ∧ 0 < d ∧ ∃ δ ∈ Ioc (0:ℝ) 1, ∃ T e,
    X.Route L R (q ((1-δ)*r)) (q r) T e 0 ∧ d ≤ e ∧ T + e ≤ ε*δ

def Rapid (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (q : ℝ → State) :=
  ∃ r ε d : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ r 0 = 0 ∧ AnalyticAt ℝ ε 0 ∧ ε 0 = 0 ∧
    AnalyticAt ℝ d 0 ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), Hit X L R q (r s) (ε s) (d s)

lemma Hit.step {s ε d C : ℝ} {n k : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hc : 0 < C) (hε : ε ≤ C*s) (hd : s^k ≤ d) (h : Hit X L R q (s^n) ε d) :
    Step X L R (fun u => q (u^n)) (C*n) k s := by
  obtain ⟨_,_,δ,hδ,T,e,hroute,hl,ht⟩ := h
  obtain ⟨v,hv,he,hb⟩ := radius_drop hn hs hδ
  refine ⟨v,hv,T,e,by rw [← he] at hroute; exact hroute,hd.trans hl,?_⟩
  apply (ht.trans (mul_le_mul_of_nonneg_right hε hδ.1.le)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hc.le

theorem Rapid.marked (h : Rapid X L R q) (hq : ContinuousAt q 0) (h₀ : q 0 = 0) :
    Marked X L R q := by
  obtain ⟨r,ε,d,hr,hr₀,hε,hε₀,hd,hh⟩ := h
  obtain ⟨n,hn,φ,hφ,hφ₀,ht,he⟩ := Param.straighten hr hr₀ (hh.mono fun _ hs => hs.1)
  obtain ⟨C,hC,hb⟩ := linear_at_zero (hε.comp_of_eq hφ hφ₀)
    (by simp [hφ₀,hε₀])
  obtain ⟨k,hk⟩ := Param.power_floor (hd.comp_of_eq hφ hφ₀)
    ((ht.eventually hh).mono fun _ hs => hs.2.1)
  apply Ray.marked (X := X) (k := k) hn (mul_pos hC (Nat.cast_pos.mpr hn)) hq h₀
  filter_upwards [ht.eventually hh,hk,he.filter_mono nhdsWithin_le_nhds,
    hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hlo heq hu hs'
  rw [heq] at hs
  rw [Real.norm_of_nonneg (show 0 < s from hs').le] at hu
  exact Hit.step hn hs' hC ((le_abs_self _).trans hu) hlo hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite analytic sign conditions may leave the choice of controls and
the number of jumps unrestricted if every witness has the indicated route. -/
theorem rapid_of_tests {P : E → Prop} {r ε d : E → ℝ} (hp : FiniteTest P)
    (hr : AnalyticAt ℝ r 0) (hr₀ : r 0 = 0) (hε : AnalyticAt ℝ ε 0) (hε₀ : ε 0 = 0)
    (hd : AnalyticAt ℝ d 0) (he : ∃ᶠ z in 𝓝 0, P z)
    (hh : ∀ᶠ z in 𝓝 0, P z → Hit X L R q (r z) (ε z) (d z)) :
    Rapid X L R q := by
  obtain ⟨γ,hγ,hγ₀,hp⟩ := hp.arc he
  have ht := hγ.continuousAt.tendsto
  rw [hγ₀] at ht
  refine ⟨_,_,_,hr.comp_of_eq hγ hγ₀,by simp [hγ₀,hr₀],
    hε.comp_of_eq hγ hγ₀,by simp [hγ₀,hε₀],hd.comp_of_eq hγ hγ₀,?_⟩
  filter_upwards [hp,(ht.eventually hh).filter_mono nhdsWithin_le_nhds] with t hs ht
  exact ht hs

end System.Ray
end STLC3
