/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z e : E} {r t δ ε η ρ κ : ℝ}

variable {ι : Type} [LinearOrder ι] {s : Set ι} {u v a b : ι}
    {Q : ι → ℝ} {Y : ι → E} {n : ℕ}

variable {T : ι → ℝ} {M N R B : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ι} {W : ι → H} {P : H →L[ℝ] E}

inductive Ladder (Q : ι → ℝ) (s : Set ι) (ρ : ℝ) :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], (ι → E) → ℕ → Prop
  | zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
      Ladder Q s ρ (0 : ι → E) 0
  | succ {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Y : ι → E} {W : ι → H}
      {P : H →L[ℝ] E} {T : ι → ℝ} {d : ℕ} :
      Step Y W P Q T s ρ → Ladder Q s ρ W d → Ladder Q s ρ Y (d+1)

lemma Drift.hits (h : Drift Y Q s e T ε (margin δ))
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hε : 0 ≤ ε)
    (hq : MonotoneOn Q s) (h₀ : ∀ x ∈ s, 0 ≤ Q x)
    (hs : OrdConnected s) (hn : (4:ℝ) < n*(δ^2/32)) :
    Hits s n (Good Y Q δ ε) := by
  have hm : margin δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have he : Directed Y Q s e ε (margin δ) :=
    ⟨h.axis,fun _ ha _ hb hab hv => h.span hs hq hε (margin_pos hd).le hm ha hb hab hv⟩
  exact he.count hd hd' hε hq h₀ hs hn

/-- Disjoint-interval version of the direction bound. The number of
intervals needed depends only on d and δ. The common smallness threshold
also depends on ε. -/
theorem directions (d : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1/16) :
    ∃ n : ℕ, 0 < n ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ {ι E : Type} [LinearOrder ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {s : Set ι} {Q : ι → ℝ} {ρ : ℝ} {Y : ι → E}, OrdConnected s →
      MonotoneOn Q s → (∀ x ∈ s, 0 ≤ Q x) → ρ ≤ r →
      Ladder Q s ρ Y d → Hits s n (Good Y Q δ ε) := by
  induction d generalizing δ with
  | zero =>
    refine ⟨1,one_pos,fun ε hε => ⟨1,one_pos,?_⟩⟩
    intro ι E _ _ _ s Q ρ Y hs hq h₀ hr hc
    cases hc
    refine Hits.one fun x hx y hy hxy => ⟨fun _ _ _ _ _ h => (h.1 rfl).elim,Or.inl ?_⟩
    intro a ha b hb hab
    have h := mul_nonneg hε.le (h₀ b (hs.out hx hy hb))
    simpa using h
  | succ d ih =>
    have hp := margin_pos hd
    have hu : margin δ ≤ 1/8 := min_le_left _ _
    obtain ⟨m,hm,hi⟩ := ih (show 0 < margin δ / 64 by positivity) (by linarith)
    obtain ⟨r,hr,h⟩ := hi 1 one_pos
    obtain ⟨n,hn⟩ := exists_nat_gt (4/(δ^2/32))
    have h' := (div_lt_iff₀ (by positivity : 0 < δ^2/32)).mp hn
    have hn' : 0 < n := Nat.pos_of_ne_zero fun h₀ => by norm_num [h₀] at h'
    refine ⟨m*n,Nat.mul_pos hm hn',fun ε hε =>
      ⟨min r (allowance (margin δ) ε),lt_min hr (allowance_pos hp hε),?_⟩⟩
    intro ι E _ _ _ s Q ρ Y hs hq h₀ hρ hc
    cases hc with
    | succ hf hw =>
      apply (h hs hq h₀ (hρ.trans (min_le_left _ _)) hw).comp hn'
      intro x hx y hy hxy hg
      have ht := hs.out hx hy
      obtain ⟨e,T,he⟩ := hf.project h₀ hq ht hp (hρ.trans (min_le_right _ _)) hg.1
      exact he.hits hd hd' hε.le (hq.mono ht) (fun x hv => h₀ _ (ht hv)) ordConnected_Icc h'

end IntervalChain
end STLC3
