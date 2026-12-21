/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleSide
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

structure Pair (K : Base l) (t : α → ℝ) where
  d : ℕ
  hd : 0 < d
  s : α → ℝ
  u : α → ℝ
  left : Side K t (1/d) s
  right : Side K t (-1/d) u

namespace Pair

def chart (i : Pair K t) (x : α) := (i.s x, i.u x)

lemma small (i : Pair K t) : Tendsto i.chart l (𝓝 0) :=
  i.left.1.prodMk_nhds i.right.1

lemma fst (i : Pair K t) : Form K i.chart i.s :=
  (Form.coord K i.small).linear (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma snd (i : Pair K t) : Form K i.chart i.u :=
  (Form.coord K i.small).linear (ContinuousLinearMap.snd ℝ ℝ ℝ)

def atlas (K : Base l) (t : α → ℝ) : Atlas K (Pair K t) (ℝ × ℝ) where
  start := ⟨1,one_pos,_,_,Side.zero _ _ _,Side.zero _ _ _⟩
  chart := chart
  small := small
  refine i j := by
    obtain ⟨s,hs,hi,hj⟩ := Side.combine i.hd j.hd i.left j.left
    obtain ⟨u,hu,hi',hj'⟩ := Side.combine i.hd j.hd i.right j.right
    let k : Pair K t := ⟨_,Nat.mul_pos i.hd j.hd,s,u,hs,hu⟩
    exact ⟨k,(hi.subst k.fst).prod (hi'.subst k.snd),
      (hj.subst k.fst).prod (hj'.subst k.snd)⟩

lemma rational {p : ℚ} (hp : 0 < p) :
    ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ p / k = 1 / (d:ℚ) := by
  have hn := Rat.num_pos.mpr hp
  have hk : 0 < p.num.toNat := by omega
  refine ⟨_,_,p.den_pos,hk,?_⟩
  rw [show (p.num.toNat:ℚ) = (p.num:ℚ) by exact_mod_cast Int.toNat_of_nonneg hn.le]
  have h : (p.num:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  conv => lhs; lhs; rw [← Rat.num_div_den p]
  field_simp

lemma small_expr (ha : Weight K t p a) (hp : p ≠ 0) (ht : Tendsto a l (𝓝 0)) :
    (atlas K t).Expr a := by
  have hh : Side K t p a := ⟨ht,Or.inr ha⟩
  rcases hp.lt_or_gt with h|h
  · obtain ⟨d,k,hd,hk,he⟩ := rational (neg_pos.mpr h)
    obtain ⟨u,hu,hu'⟩ := hh.root hk
    rw [neg_div] at he
    rw [show p/k = -1/(d:ℚ) by rw [neg_div,← he,neg_neg]] at hu
    let i : Pair K t := ⟨d,hd,_,u,Side.zero _ _ _,hu⟩
    exact ⟨i,(i.snd.pow k).congr hu'⟩
  obtain ⟨d,k,hd,hk,he⟩ := rational h
  obtain ⟨s,hs,hs'⟩ := hh.root hk
  rw [he] at hs
  let i : Pair K t := ⟨d,hd,s,_,hs,Side.zero _ _ _⟩
  exact ⟨i,(i.fst.pow k).congr hs'⟩

end Pair
end Tame
end STLC3
