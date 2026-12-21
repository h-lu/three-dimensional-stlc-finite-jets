/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

variable {a b : ℝ} {p q : ℝ[X]}

lemma sign_interval (hab : a < b) (h : ∀ x ∈ Ioo a b, p.eval x ≠ 0) :
    right a p = left b p := by
  obtain ⟨x,hx,he⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b from
    Ioo_mem_nhdsGT hab) (eventually_right a p)).exists
  obtain ⟨y,hy,he'⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[<] b, x ∈ Ioo a b from
    Ioo_mem_nhdsLT hab) (eventually_left b p)).exists
  rw [← he,← he',sgn,sgn,isPreconnected_Ioo.sign_eq_of_continuousOn p.continuousOn h hx hy]

def sumIn (s : Finset ℝ) (a b : ℝ) (f : ℝ → ℝ) :=
  ∑ x ∈ s, if x ∈ Ioo a b then f x else 0

lemma sumIn_split (s : Finset ℝ) (f : ℝ → ℝ) {c : ℝ} (hc : c ∈ s) (hx : c ∈ Ioo a b) :
    sumIn s a b f = sumIn (s.erase c) a c f + sumIn (s.erase c) c b f + f c := by
  unfold sumIn
  rw [← Finset.sum_erase_add s _ hc,ite_eq_left hx,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x h
  have hn := (Finset.mem_erase.mp h).1
  simp only [mem_Ioo]
  rcases lt_or_gt_of_ne hn with he|he
  · simp [he,he.not_gt,he.trans hx.2]
  · simp [he,he.not_gt,hx.1.trans he]

lemma jumps (s : Finset ℝ) (hab : a < b)
    (hs : ∀ x ∈ Ioo a b, p.eval x = 0 → x ∈ s) :
    sumIn s a b (fun x => jump x p) = left b p - right a p := by
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    by_cases h : ∃ x ∈ s, x ∈ Ioo a b
    · obtain ⟨x,hx,hx'⟩ := h
      have ha := ih (s.erase x) (Finset.erase_ssubset hx) hx'.1
        (fun y hy he => Finset.mem_erase.mpr
          ⟨hy.2.ne,hs y ⟨hy.1,hy.2.trans hx'.2⟩ he⟩)
      have hb := ih (s.erase x) (Finset.erase_ssubset hx) hx'.2
        (fun y hy he => Finset.mem_erase.mpr
          ⟨hy.1.ne',hs y ⟨hx'.1.trans hy.1,hy.2⟩ he⟩)
      rw [sumIn_split s _ hx hx',ha,hb,jump]
      ring
    · rw [sign_interval hab (p := p) (fun x hx he => h ⟨x,hs x hx he,hx⟩),sub_self]
      exact Finset.sum_eq_zero (fun x hx => ite_eq_right (fun he => h ⟨x,hx,he⟩))

def index (a b : ℝ) (p q : ℝ[X]) := sumIn p.roots.toFinset a b (fun x => loc x p q)

@[simp] lemma index_zero_left (a b : ℝ) (q : ℝ[X]) : index a b 0 q = 0 := by
  simp [index,sumIn]

@[simp] lemma index_zero_right (a b : ℝ) (p : ℝ[X]) : index a b p 0 = 0 := by
  simp [index,sumIn]

lemma index_extend (a b : ℝ) (p q : ℝ[X]) (s : Finset ℝ) (hs : p.roots.toFinset ⊆ s) :
    index a b p q = sumIn s a b (fun x => loc x p q) := by
  apply Finset.sum_subset hs
  intro x _ hx
  by_cases hp : p = 0
  · simp [hp]
  have hn : p.eval x ≠ 0 := fun h => hx (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
  simp [loc_ne hn]

theorem index_reciprocity (hab : a < b) (p q : ℝ[X]) :
    index a b p q + index a b q p = left b (p*q) - right a (p*q) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  let s := p.roots.toFinset ∪ q.roots.toFinset
  have hs : ∀ x ∈ Ioo a b, (p*q).eval x = 0 → x ∈ s := by
    intro x _ he
    rw [eval_mul,mul_eq_zero] at he
    simpa only [s,Finset.mem_union,Multiset.mem_toFinset,mem_roots hp,mem_roots hq,IsRoot]
      using he
  rw [index_extend a b p q s Finset.subset_union_left,
    index_extend a b q p s Finset.subset_union_right,← jumps s hab hs]
  unfold sumIn
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by split <;> simp [loc_symm])

lemma index_add (a b : ℝ) (p q r : ℝ[X]) :
    index a b p (q+r*p) = index a b p q := by simp only [index,loc_add]

lemma index_scale (a b : ℝ) (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    index a b p (C c * q) = index a b p q := by simp only [index,loc_scale _ _ _ hc]

theorem query (a b : ℝ) (p g : ℝ[X]) :
    index a b p (derivative p * g) =
      2 * sumIn p.roots.toFinset a b (fun x => sgn (g.eval x)) := by
  by_cases hp : p = 0
  · simp [hp,sumIn]
  unfold index sumIn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have he : p.eval x = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hx)
  dsimp only
  rw [loc_query hp he]
  split <;> simp

end Sturm
end STLC3
