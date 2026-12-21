/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FilterAtlas
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {I : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Atlas K I V} {f g m n u v : α → ℝ}

/-- Positive monomials available over the chosen coordinates. -/
structure Scale (A : Atlas K I V) where
  monomial : (α → ℝ) → Prop
  one : monomial (fun _ => 1)
  pos : ∀ {m}, monomial m → ∀ᶠ x in l, 0 < m x
  mul : ∀ {m n}, monomial m → monomial n → monomial (fun x => m x*n x)
  inv : ∀ {m}, monomial m → monomial (fun x => (m x)⁻¹)
  root : ∀ {m} {d : ℕ}, 0 < d → monomial m → monomial (fun x => m x ^ (d:ℝ)⁻¹)
  limit : ∀ {m}, monomial m → (∃ a : ℝ, Tendsto m l (𝓝 a)) ∨ Tendsto m l atTop
  bounded : ∀ {m} {a : ℝ}, monomial m → Tendsto m l (𝓝 a) → A.Expr m
  congr : ∀ {m n}, monomial m → m =ᶠ[l] n → monomial n

namespace Scale
variable {S : Scale A}

lemma div (S : Scale A) (hm : S.monomial m) (hn : S.monomial n) :
    S.monomial (fun x => m x / n x) :=
  S.congr (S.mul hm (S.inv hn)) (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)

lemma ratio (S : Scale A) (hm : S.monomial m) (hn : S.monomial n) :
    A.Expr (fun x => m x / n x) ∨ A.Expr (fun x => n x / m x) := by
  rcases S.limit (S.div hm hn) with ⟨_,h⟩|h
  · exact Or.inl (S.bounded (S.div hm hn) h)
  right
  exact S.bounded (S.div hn hm) (h.inv_tendsto_atTop.congr' (Eventually.of_forall fun x =>
    inv_div (m x) (n x)))

def Factor (S : Scale A) (f : α → ℝ) :=
  (∀ᶠ x in l, f x = 0) ∨ ∃ m u : α → ℝ, S.monomial m ∧ A.Expr u ∧
    (∃ c : ℝ, c ≠ 0 ∧ Tendsto u l (𝓝 c)) ∧ ∀ᶠ x in l, f x = m x * u x

def Normal (S : Scale A) := ∀ {u}, A.Expr u → S.Factor u

namespace Factor

lemma congr (h : S.Factor f) (he : f =ᶠ[l] g) : S.Factor g := by
  rcases h with h|⟨m,u,hm,hu,hc,h⟩
  · exact Or.inl (he.symm.trans h)
  exact Or.inr ⟨m,u,hm,hu,hc,he.symm.trans h⟩

lemma monomial (hm : S.monomial m) : S.Factor m :=
  Or.inr ⟨m,fun _ => 1,hm,A.const _,⟨1,one_ne_zero,tendsto_const_nhds⟩,
    Eventually.of_forall fun _ => (mul_one _).symm⟩

lemma unit (S : Scale A) (hu : A.Expr u) {c : ℝ} (hc : c ≠ 0) (ht : Tendsto u l (𝓝 c)) :
    S.Factor u :=
  Or.inr ⟨fun _ => 1,u,S.one,hu,⟨c,hc,ht⟩,Eventually.of_forall fun _ => (one_mul _).symm⟩

lemma mul (h : S.Factor f) (h' : S.Factor g) : S.Factor (fun x => f x*g x) := by
  rcases h with h|⟨m,u,hm,hu,⟨a,ha,ht⟩,h⟩
  · exact Or.inl (h.mono fun _ hx => by simp [hx])
  rcases h' with h'|⟨n,v,hn,hv,⟨b,hb,hs⟩,h'⟩
  · exact Or.inl (h'.mono fun _ hx => by simp [hx])
  refine Or.inr ⟨_,_,S.mul hm hn,hu.mul hv,⟨_,mul_ne_zero ha hb,ht.mul hs⟩,?_⟩
  filter_upwards [h,h'] with x hx hx'
  rw [hx,hx']
  ring

lemma inv (h : S.Factor f) : S.Factor (fun x => (f x)⁻¹) := by
  rcases h with h|⟨m,u,hm,hu,⟨a,ha,ht⟩,h⟩
  · exact Or.inl (h.mono fun _ hx => by simp [hx])
  refine Or.inr ⟨_,_,S.inv hm,hu.inv ht ha,⟨_,inv_ne_zero ha,ht.inv₀ ha⟩,?_⟩
  filter_upwards [h] with x hx
  rw [hx,mul_inv]

lemma div (h : S.Factor f) (h' : S.Factor g) : S.Factor (fun x => f x/g x) :=
  (h.mul h'.inv).congr (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)

lemma sign (h : S.Factor f) :
    (∀ᶠ x in l, f x = 0) ∨ (∀ᶠ x in l, f x < 0) ∨ (∀ᶠ x in l, 0 < f x) := by
  rcases h with h|⟨m,u,hm,_,⟨a,ha,ht⟩,h⟩
  · exact Or.inl h
  right
  rcases lt_or_gt_of_ne ha with hn|hn
  · left
    filter_upwards [h,S.pos hm,ht.eventually (gt_mem_nhds hn)] with x he hp hq
    rw [he]
    exact mul_neg_of_pos_of_neg hp hq
  right
  filter_upwards [h,S.pos hm,ht.eventually (lt_mem_nhds hn)] with x he hp hq
  rw [he]
  exact mul_pos hp hq

end Factor
end Scale
end Tame
end STLC3
