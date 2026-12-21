/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {f g : ℝ → ℝ} {d e : ℕ} {j k : ℚ} {a b c : ℝ}

/-- The restriction on exponents imposed by one common ramification. -/
def Lattice (d : ℕ) (k : ℚ) := ∃ n : ℤ, k = (n:ℚ)/d

/-- Laurent expansion with denominator d, allowing the zero germ. -/
def OnGrid (d : ℕ) (f : ℝ → ℝ) :=
  ∃ (n : ℤ) (u : ℝ → ℝ), AnalyticAt ℝ u 0 ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = s^n * u s

lemma Laurent.onGrid {n : ℤ} (h : Laurent f d n) : OnGrid d f := by
  obtain ⟨_,u,hu,_,he⟩ := h
  exact ⟨n,u,hu,he⟩

lemma OnGrid.zero (d : ℕ) : OnGrid d (fun _ => 0) :=
  ⟨0,fun _ => 0,analyticAt_const,by simp⟩

lemma OnGrid.congr (h : OnGrid d f) (hd : 0 < d) (he : f =ᶠ[𝓝[>] 0] g) : OnGrid d g := by
  obtain ⟨n,u,hu,hh⟩ := h
  exact ⟨n,u,hu,((powers hd).eventually he |>.and hh).mono fun _ h => h.1.symm.trans h.2⟩

lemma OnGrid.mul_const (h : OnGrid d f) (a : ℝ) : OnGrid d (fun x => a*f x) := by
  obtain ⟨n,u,hu,he⟩ := h
  exact ⟨n,fun x => a*u x,analyticAt_const.fun_mul hu,he.mono fun _ h => by dsimp only; rw [h]; ring⟩

lemma OnGrid.factor {n m : ℤ} {u : ℝ → ℝ} (h : AnalyticAt ℝ u 0) (hm : m ≤ n)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = s^n * u s) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = s^m * v s := by
  refine ⟨fun s => s^(n-m).toNat*u s,(analyticAt_id.fun_pow _).fun_mul h,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  rw [hs,← mul_assoc,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hm),
    ← zpow_add₀ hp.ne',add_sub_cancel]

lemma OnGrid.add (h : OnGrid d f) (h' : OnGrid d g) : OnGrid d (fun x => f x+g x) := by
  obtain ⟨n,u,hu,he⟩ := h
  obtain ⟨m,v,hv,he'⟩ := h'
  obtain ⟨p,hp,hp'⟩ := factor hu (min_le_left n m) he
  obtain ⟨q,hq,hq'⟩ := factor hv (min_le_right n m) he'
  exact ⟨min n m,_,hp.fun_add hq,(hp'.and hq').mono fun _ h => by dsimp only; rw [h.1,h.2,mul_add]⟩

lemma OnGrid.sub (h : OnGrid d f) (h' : OnGrid d g) : OnGrid d (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.mul_const (-1))

lemma OnGrid.power (hd : 0 < d) (h : Lattice d k) : OnGrid d (fun r => r^(k:ℝ)) := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨n,fun _ => 1,analyticAt_const,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,← Real.rpow_natCast_mul hs.le,
    mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity),Real.rpow_intCast,mul_one]

lemma OnGrid.lattice (h : OnGrid d f) (hd : 0 < d) (ha : a ≠ 0)
    (ht : Tendsto (fun r => f r/r^(k:ℝ)) (𝓝[>] 0) (𝓝 a)) : Lattice d k := by
  obtain ⟨n,u,hu,he⟩ := h
  have hn : ¬∀ᶠ x in 𝓝 (0:ℝ), u x = 0 := by
    intro hz
    obtain ⟨s,hs,hz,ht⟩ := (he.and ((hz.filter_mono nhdsWithin_le_nhds).and
      ((powers hd).eventually (ht.eventually_ne ha)))).exists
    exact ht (by rw [hs,hz,mul_zero,zero_div])
  obtain ⟨m,a,ha',v,hv,hv',huv⟩ := Leading.exists_of_nonzero hu hn
  have hl : Laurent f d (n+m) := by
    refine ⟨hd,v,hv,hv'.trans_ne ha',?_⟩
    filter_upwards [he,huv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hh hp
    rw [hs,hh,smul_eq_mul,zpow_add₀ (show 0 < s from hp).ne',zpow_natCast,mul_assoc]
  obtain ⟨b,hb,ht'⟩ := hl.scaled
  exact ⟨n+m,by exact_mod_cast unique_exponent ha hb ht ht'⟩

lemma uniform_grid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {F : ι → E × ℝ → ℝ} (hf : ∀ i, Func (F i)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i x, OnGrid d (fun r => F i (x,r)) := by
  obtain ⟨d,hd,s,he⟩ := uniform_list hf
  refine ⟨d,hd,?_⟩
  intro i x
  rcases he i x with h|⟨_,_,h⟩
  · exact (OnGrid.zero d).congr hd (h.mono fun _ hh => hh.symm)
  exact h.onGrid

end Tame.Radius
end STLC3
