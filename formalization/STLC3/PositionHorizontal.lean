/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

variable {α β : ℝ → ℝ}

def Follow (k : Kernel) (A H B : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Down (row k t (H t)) (A t) (B t)

def Partner (k : Kernel) (L U : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (A H : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Down (row k t (H t)) (A t) (χ (t,H t)) ∧ Valid k L U χ (t,H t)

lemma down_eventual (hk : Func k) (ha : one.known A) (hh : one.known H) (hb : one.known B)
    (he : ∃ᶠ t in 𝓝[>] (0:ℝ), Down (row k t (H t)) (A t) (B t)) :
    Follow k A H B :=
  (down_rel hk (Func.fst (E := ℝ × ℝ) (F := ℝ × ℝ))
    (Func.fst.comp Func.snd) (Func.snd.comp Func.snd)).frequent
      ((regular.point.prod (one.tuple_scalar hh)).prod
        ((one.tuple_scalar ha).prod (one.tuple_scalar hb))) he

lemma boundary_family (hk : Func k) :
    ∃ s : Finset (ℝ × ℝ → ℝ), (∀ χ ∈ s, Func χ) ∧
      ∀ t v y, Boundary (row k t v) y → ∃ χ ∈ s, y = χ (t,v) := by
  classical
  obtain ⟨p,hp,hp'⟩ := ((Func.const 0).le (deriv_func hk)).fronts
  obtain ⟨q,hq,hq'⟩ := ((deriv_func hk).le (Func.const 0)).fronts
  refine ⟨p ∪ q,fun χ h => (Finset.mem_union.mp h).elim (hp χ) (hq χ),?_⟩
  intro t v y hy
  rcases hy with hy|hy
  · obtain ⟨χ,hχ,he⟩ := hp' (t,v) y hy
    exact ⟨χ,Finset.mem_union_left _ hχ,he⟩
  obtain ⟨χ,hχ,he⟩ := hq' (t,v) y hy
  exact ⟨χ,Finset.mem_union_right _ hχ,he⟩

theorem Strip.horizontal (S : Strip k L U C M) :
    ∃ s : Finset (ℝ × ℝ → ℝ), (∀ χ ∈ s, Func χ) ∧
      ∀ A H, Test k L U C A H →
        Follow k A H L ∨ Follow k A H U ∨ ∃ χ : ↥s, Partner k L U χ A H := by
  obtain ⟨s,hs,hs'⟩ := boundary_family S.tame
  refine ⟨s,hs,fun A H T => ?_⟩
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), Down (row k t (H t)) (A t) (L t) ∨
      Down (row k t (H t)) (A t) (U t) ∨
      ∃ χ : ↥s, Down (row k t (H t)) (A t) (χ.val (t,H t)) ∧ Valid k L U χ (t,H t) := by
    filter_upwards [S.valid,T.side] with t R ht
    obtain ⟨y,hy,hd,h⟩ := descend (row k t (H t)) ht.1
    rcases h with rfl|rfl|h
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    obtain ⟨ψ,hψ,rfl⟩ := hs' t (H t) y h
    exact Or.inr (Or.inr ⟨⟨ψ,hψ⟩,hd,hy,h.zero ((R.regular _ ht.2.1).cont _ hy)⟩)
  rcases frequently_or_distrib.mp he.frequently with he|he
  · exact Or.inl (down_eventual S.tame T.pos T.high.known S.left.known he)
  right
  rcases frequently_or_distrib.mp he with he|he
  · exact Or.inl (down_eventual S.tame T.pos T.high.known S.right.known he)
  obtain ⟨ψ,hψ⟩ := frequently_exists.mp he
  have hv := hs _ ψ.property
  have hh := regular.point.prod (one.tuple_scalar T.high.known)
  exact Or.inr ⟨ψ,(down_eventual S.tame T.pos T.high.known (hv one hh).scalar
    (hψ.mono fun _ h => h.1)).and
    ((valid_rel S.tame S.lower S.upper hv).frequent hh (hψ.mono fun _ h => h.2))⟩

end Position
end STLC3
