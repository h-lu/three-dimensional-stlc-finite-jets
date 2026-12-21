/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Lag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

open Positions
variable {a : ℕ} {I : List (Label m)}
    {M N : System.Move} {α : ℝ} {u v : Plan m}


structure Rates where
  degree : ℕ
  lagAt : Fin n → ℕ
  coeffAt : Times n
  pos : 0 < degree
  small : ∀ r, 2*lagAt r < degree
  large : ∀ r, 1 ≤ coeffAt r
  mono : Monotone lagAt
  base : ∀ᶠ s in 𝓝[>] (0:ℝ), f.price s = s^degree
  formula : ∀ᶠ z in 𝓝 (f.theta,(0:ℝ)), 0 < z.2 → ∀ r,
    f.actual z r = z.2^(degree-lagAt r) * (coeffAt r * z.1 r)
  groups : ∀ {a I} (h : f.Node a I) (g t : Fin B) x y,
    lagAt (h.slot g x) + f.exponent * t.val =
      lagAt (h.slot t y) + f.exponent * g.val

variable {f}

lemma Node.lag_group (h : f.Node a I) {p : Fin D → ℕ} (hp : Powers f.depth p D)
    (g t : Fin B) (x y : Fin (band B f.depth.val)) :
    lag B f.depth p (h.slot g x) + t.val = lag B f.depth p (h.slot t y) + g.val := by
  have he (b : Fin B) : b.val = ∑ k : Fin D, if k = f.depth then b.val else 0 := by simp
  conv => lhs; rhs; rw [he t]
  conv => rhs; rhs; rw [he g]
  rw [lag,lag,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : f.depth ≤ k
  · obtain ⟨u,hu⟩ := h.numbering k hk (Nat.zero_lt_of_lt g.isLt)
    rw [ite_eq_left hk,ite_eq_left hk,hu,hu]
    by_cases hh : k = f.depth
    · subst k
      simp only [ite_true,hp.1,one_mul]
      omega
    simp [hh]
  simp [hk,(lt_of_not_ge hk).ne]

theorem PriceLaw.rates (h : f.PriceLaw) : Nonempty f.Rates := by
  obtain ⟨p,L,hp,hL,he⟩ := h
  obtain ⟨s,hs,hc,hs'⟩ := (((vertical f.theta).eventually he).and
    (f.germ.line.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one' ℝ))))).exists
  have hu := hs hs'.1
  have h₁ : Valid (f.layer (f.theta,s)) := hc.1.1
  have h₂ : f.basicPrice (f.theta,s) < (floorPrice n (f.layer (f.theta,s)))^2 := hc.2.2.1
  have hf := h₁.floor_pos n
  have ht := mul_lt_mul_of_pos_right h₂ hf
  rw [← pow_succ,hu.2,hu.1] at ht
  rw [hu.1] at h₁
  have hlag (r : Fin n) := lag_lt B f.depth f.frozen p r
    ⟨pow_pos hs'.1 _,pow_le_one₀ hs'.1.le hs'.2.le⟩ h₁ ht
  have hd := f.germ.pos
  refine ⟨⟨f.exponent*L,fun r => f.exponent * lag B f.depth p r,
    fun r => (fixedDivisor B f.depth f.frozen r)⁻¹,Nat.mul_pos hd hL,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r
    rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by have := hlag r; omega) hd
  · intro r
    exact (one_le_inv₀ (fixedDivisor_valid _ _ _ _).1).mpr (fixedDivisor_valid _ _ _ _).2
  · exact fun _ _ hh => Nat.mul_le_mul_left _ (lag_mono _ _ _ hh)
  · filter_upwards [(vertical f.theta).eventually he,self_mem_nhdsWithin] with r hr hr'
    rw [pow_mul]
    exact (hr hr').2
  · filter_upwards [he] with z hz hpos r
    obtain ⟨hy,hw⟩ := hz hpos
    rw [hy] at hw
    rw [actual,factors,hy,← Nat.mul_sub,pow_mul]
    exact billed B f.depth f.frozen p r z.1 (pow_pos hpos _) hw (by have := hlag r; omega)
  intro a I hn g t x y
  rw [← Nat.mul_add,← Nat.mul_add,hn.lag_group hp]

end Hierarchy.Family
end STLC3
