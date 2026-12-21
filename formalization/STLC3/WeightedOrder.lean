/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonicFamily

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial Companion

variable {ι : Type*} [Finite ι] {c : ℝ → ι → ℝ} {m : ℕ} {w : ι → ℕ}

/-- Extract the maximal common weighted power after a single ramification
divisible by all weights. Some normalized coordinate is a unit. -/
theorem weighted (hc : ∀ i, AnalyticAt ℝ (fun x => c x i) 0)
    (hn : ¬∀ᶠ x in 𝓝 (0:ℝ), c x = 0) (hm : 0 < m) (hw : ∀ i, w i ∣ m) :
    ∃ (k : ℕ) (q : ℝ → ι → ℝ), (∀ i, AnalyticAt ℝ (fun x => q x i) 0) ∧
      q 0 ≠ 0 ∧ (c 0 = 0 → 0 < k) ∧
      (∀ i, (∀ x, c x i = 0) → q 0 i = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, c (t^m) i = t^(k * w i) * q t i := by
  classical
  let term := fun (i : ι) (k : ℕ) =>
    ∃ v : ℝ, v ≠ 0 ∧ Leading (k*w i) (fun t => c (t^m) i) v
  have exists_term (i : ι) (hi : ¬∀ᶠ x in 𝓝 (0:ℝ), c x i = 0) : ∃ k, term i k := by
    obtain ⟨d,v,hv,hl⟩ := Leading.exists_of_nonzero (hc i) hi
    refine ⟨m*d/(w i),v,hv,?_⟩
    rw [Nat.div_mul_cancel (dvd_mul_of_dvd_left (hw i) d)]
    simpa using hl.rescale 1 hm
  have hex : ∃ k, ∃ i, term i k := by
    by_contra! h
    apply hn
    have hz : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, c t i = 0 := by
      apply eventually_all.mpr
      intro i
      by_contra hi
      obtain ⟨k,hk⟩ := exists_term i hi
      exact h k i hk
    exact hz.mono (fun x hx => funext hx)
  let k := Nat.find hex
  obtain ⟨j,v,hv,hl⟩ := Nat.find_spec hex
  have hs (i : ι) : ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), c (t^m) i = t^(k*w i) * f t := by
    by_cases hi : ∀ᶠ x in 𝓝 (0:ℝ), c x i = 0
    · have ht : Tendsto (fun t : ℝ => t^m) (𝓝 0) (𝓝 0) := by
        simpa [hm.ne'] using (continuousAt_id (x := (0:ℝ))).tendsto.pow m
      exact ⟨fun _ => 0,analyticAt_const,(ht.eventually hi).mono
        (fun t h => h.trans (mul_zero _).symm)⟩
    obtain ⟨n,hn'⟩ := exists_term i hi
    have hle : k*w i ≤ n*w i := Nat.mul_le_mul_right _ (Nat.find_min' hex ⟨i,hn'⟩)
    obtain ⟨v,_,hf⟩ := hn'
    have he : ∃ v, Leading (k*w i) (fun t => c (t^m) i) v := by
      rcases hle.eq_or_lt with he|he
      · rw [he]; exact ⟨v,hf⟩
      · exact ⟨0,hf.mono he⟩
    obtain ⟨_,f,hf,_,h⟩ := he
    exact ⟨f,hf,h⟩
  choose f hf he using hs
  have hq (i : ι) : Leading (k*w i) (fun t => c (t^m) i) (f i 0) :=
    ⟨f i,hf i,rfl,he i⟩
  have hj : f j 0 ≠ 0 := ((hq j).unique hl).trans_ne hv
  refine ⟨k,fun t i => f i t,hf,fun he => hj (congrFun he j),?_,?_,eventually_all.mpr he⟩
  · intro h₀
    by_contra! h
    have hk := Nat.eq_zero_of_le_zero h
    apply hj
    have hh := (he j).self_of_nhds
    simpa [hk,hm.ne',h₀] using hh.symm
  · intro i hi
    exact (hq i).unique ((Leading.zero _).congr
      (Eventually.of_forall (fun t => (hi (t^m)).symm)))


theorem Family.normalize {p : ℝ → ℝ[X]} (hp : Family p)
    (hn : ∃ᶠ x in 𝓝 (0:ℝ), p x ≠ 0) :
    ∃ q : ℝ → ℝ[X], Family q ∧ q 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ y, (p x).eval y = 0 ↔ (q x).eval y = 0 := by
  obtain ⟨d,hd⟩ := hp.deg
  let c := fun x (i : Fin (d+1)) => (p x).coeff i
  have hc (x : ℝ) : Sturm.series (c x) = p x := by
    unfold Sturm.series c
    rw [Fin.sum_univ_eq_sum_range (fun n => C ((p x).coeff n) * X^n)]
    exact ((p x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd x))).symm
  have hne : ¬∀ᶠ x in 𝓝 (0:ℝ), c x = 0 := by
    intro he
    obtain ⟨x,hx,hz⟩ := (hn.and_eventually he).exists
    exact hx ((hc x).symm.trans (by simp [hz,Sturm.series]))
  obtain ⟨k,q,hq,hq₀,_,_,he⟩ := weighted (c := c) (w := fun _ => 1)
    (fun i => hp.coeff i) hne one_pos (fun _ => dvd_refl _)
  refine ⟨_,Family.series hq,?_,?_⟩
  · intro h
    apply hq₀
    funext i
    rw [← series_coeff (q 0) i,h,coeff_zero]
    rfl
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hx'
  have hpow : x^k ≠ 0 := pow_ne_zero _ (show 0 < x from hx').ne'
  simp only [pow_one,mul_one] at hx
  intro y
  rw [← hc, Sturm.series,Sturm.series,eval_finsetSum,eval_finsetSum]
  simp only [eval_mul,eval_C,hx,mul_assoc,← Finset.mul_sum,mul_eq_zero,
    or_iff_right hpow]

theorem scale_poly {d : ℕ} {c : ℝ → Coeff d} (hc : ∀ i, AnalyticAt ℝ (fun x => c x i) 0)
    (hn : ¬∀ᶠ x in 𝓝 (0:ℝ), c x = 0) (hc₀ : c 0 = 0) :
    ∃ (k : ℕ) (q : ℝ → Coeff d), 0 < k ∧ (∀ i, AnalyticAt ℝ (fun x => q x i) 0) ∧
      q 0 ≠ 0 ∧ (∀ i, (∀ x, c x i = 0) → q 0 i = 0) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, poly (c (s^d.factorial)) (s^k*y) =
        (s^k)^d * poly (q s) y := by
  obtain ⟨k,q,hq,hq₀,hk,hz,he⟩ := weighted hc hn (Nat.factorial_pos d)
    (w := fun i => d-i.val) (fun i => Nat.dvd_factorial
      (Nat.sub_pos_of_lt i.isLt) (Nat.sub_le _ _))
  refine ⟨k,q,hk hc₀,hq,hq₀,hz,?_⟩
  filter_upwards [he] with s hs
  intro y
  rw [poly,poly,mul_add,mul_pow,ev_apply,ev_apply,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hs i,mul_pow,pow_mul,← mul_assoc,mul_right_comm _ (y^i.val),
    ← pow_add,Nat.add_sub_of_le i.isLt.le,mul_assoc]

end Sturm
end STLC3
