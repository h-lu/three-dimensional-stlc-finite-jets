/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JointExpansion
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {l : Filter E} {K : Base l}

namespace Radius

variable {d e D : ℕ} {k : ℤ} {f A : E × ℝ → ℝ} {x : E}

lemma Joint.reindex (h : Joint f d k A x) (he : 0 < e) : Joint f (d*e) ((e:ℤ)*k)
    (fun z => A (z.1,z.2^e)) x := by
  let B := fun z : E × ℝ => (z.1,z.2^e)
  have hb : AnalyticAt ℝ B (x,0) := (analytic_fst _).prod ((analytic_snd _).fun_pow _)
  have he' : B (x,0) = (x,0) := by simp [B,zero_pow he.ne']
  refine ⟨h.1.comp_of_eq hb he',?_⟩
  have ht := hb.continuousAt.tendsto
  rw [he'] at ht
  filter_upwards [ht.eventually h.2] with z hz hp
  rw [Nat.mul_comm,pow_mul,zpow_mul,zpow_natCast]
  exact hz (pow_pos hp _)

/-- Analytic extension after multiplying by the m-th power of r
and substituting r = s^d. -/
def Extends (f : E × ℝ → ℝ) (d m : ℕ) (A : E × ℝ → ℝ) (x : E) :=
  AnalyticAt ℝ A (x,0) ∧ ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0 < z.2 →
    (z.2^d)^m * f (z.1,z.2^d) = A z

lemma Joint.clear {m : ℕ} (h : Joint f d k A x) (hm : 0 ≤ ((d*m:ℕ):ℤ) + k) :
    Extends f d m (fun z => z.2 ^ (((d*m:ℕ):ℤ) + k).toNat * A z) x := by
  refine ⟨((analytic_snd _).fun_pow _).fun_mul h.1,?_⟩
  filter_upwards [h.2] with z hz hp
  rw [hz hp,← mul_assoc,← pow_mul,← zpow_natCast z.2 (((d*m:ℕ):ℤ)+k).toNat,Int.toNat_of_nonneg hm,
    zpow_add₀ hp.ne',zpow_natCast]

variable {ι : Type*} [Fintype ι] {F₀ : ι → E × ℝ → ℝ}

lemma common (h : Regular K) (hf : ∀ i, Func (F₀ i)) :
    ∃ D, 0 < D ∧ ∃ (k : ι → ℤ) (A : ι → E × ℝ → ℝ),
      ∀ᶠ x in l, ∀ i, Joint (F₀ i) D (k i) (A i) x := by
  choose d hd k A hA using fun i => joint h (hf i)
  let D := ∏ i, d i
  have hD : 0 < D := Finset.prod_pos fun i _ => hd i
  let e := fun i => D / d i
  refine ⟨D,hD,fun i => (e i:ℤ)*k i,fun i z => A i (z.1,z.2^(e i)),eventually_all.mpr ?_⟩
  intro i
  have hh : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have he : 0 < e i := Nat.div_pos (Nat.le_of_dvd hD hh) (hd i)
  filter_upwards [(hA i).2] with x hx
  have ht := hx.reindex he
  rw [show d i * e i = D from Nat.mul_div_cancel' hh] at ht
  exact ht

theorem extend_list (h : Regular K) (hf : ∀ i, Func (F₀ i)) :
    ∃ D, 0 < D ∧ ∃ (m : ℕ) (A : ι → E × ℝ → ℝ),
      ∀ᶠ x in l, ∀ i, Extends (F₀ i) D m (A i) x := by
  obtain ⟨D,hD,k,A,hh⟩ := common h hf
  let m := ∑ i, (k i).natAbs
  refine ⟨D,hD,m,fun i z => z.2 ^ (((D*m:ℕ):ℤ) + k i).toNat * A i z,?_⟩
  filter_upwards [hh] with x hx i
  apply (hx i).clear
  have hm : (k i).natAbs ≤ m := Finset.single_le_sum
    (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have ht : m ≤ D*m := Nat.le_mul_of_pos_left _ hD
  omega

end Radius
end Tame
end STLC3
