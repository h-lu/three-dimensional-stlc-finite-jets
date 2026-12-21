/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WalkRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Crossing
variable {a b t u v x y z T σ : ℝ} {g h p q : ℝ → ℝ} {s : Set ℝ}

lemma Few.between {n : ℕ} (h : Few T p n) (A : Set ℝ)
    (hs : A ⊆ Icc 0 T)
    (hh : ∀ x ∈ A, ∀ y ∈ A, x < y → ∃ z ∈ Ioo x y, p z = 0) :
    ∃ S : Finset ℝ, S.card ≤ n+1 ∧ A ⊆ S := by
  classical
  obtain ⟨s,hn,he⟩ := h
  let r := fun x => (s.filter (· < x)).card
  have hr : MapsTo r A (Finset.range (n+1) : Set ℕ) :=
    fun _ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((s.card_filter_le _).trans hn))
  have hm : StrictMonoOn r A := by
    intro x hx y hy hxy
    obtain ⟨z,hz,hz'⟩ := hh x hx y hy hxy
    have hi := he z ⟨(hs hx).1.trans_lt hz.1,hz.2.le.trans (hs hy).2⟩ hz'
    apply Finset.card_lt_card
    refine ⟨fun a ha => ?_,fun hn => ?_⟩
    · obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hax.trans hxy⟩
    exact hz.1.not_gt (Finset.mem_filter.mp (hn (Finset.mem_filter.mpr ⟨hi,hz.2⟩))).2
  have ha := Set.Finite.of_injOn hr hm.injOn (Finset.finite_toSet _)
  have hf : (ha.toFinset : Set ℝ) = A := by simp
  refine ⟨ha.toFinset,?_,hf.ge⟩
  exact (Finset.card_le_card_of_injOn r (hf.symm ▸ hr) (hf.symm ▸ hm.injOn)).trans_eq
    (Finset.card_range _)

end Crossing

namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {r x y t d a σ : ℝ} {j} {l : Fin n}

open STLC3.Crossing Tame
variable {p q p' q' : State → ℝ}

variable {f} {g : ℝ → ℝ}

theorem Rises.between (h : f.Rises s p q g σ) (hp : Continuous (p ∘ f.walk s))
    (hx : 0 ≤ x) (hy : y ≤ f.duration s) (hxy : x < y)
    (h₁ : OnGraph p q g (f.walk s x)) (h₂ : OnGraph p q g (f.walk s y)) :
    ∃ z ∈ Ioo x y, p (f.walk s z) = 0 := by
  by_contra! hn
  have hm (t : ℝ) (ht : t ∈ Icc x y) : 0 < p (f.walk s t) := by
    by_contra! he
    obtain ⟨u,hu,hu'⟩ := isPreconnected_Icc.intermediate_value ht
      (left_mem_Icc.mpr hxy.le) hp.continuousOn
      (show 0 ∈ Icc (p (f.walk s t)) (p (f.walk s x)) from ⟨he,h₁.1.le⟩)
    change p (f.walk s u) = 0 at hu'
    exact hn u ⟨hu.1.lt_of_ne (fun h => h₁.1.ne' (h.symm ▸ hu')),
      hu.2.lt_of_ne (fun h => h₂.1.ne' (h ▸ hu'))⟩ hu'
  have hu := h x y hx hxy hy hm (by simp [h₁.2])
  simp [h₂.2] at hu

namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem graph_crossings (hc : f.Common) (hp : Level F p) (hq : Level F q)
    (hn : wedge F p q ≠ 0) (hg : Func g) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ R : Finset ℝ, R.card ≤ 4 ∧
      ∀ x ∈ Icc 0 (f.duration s), OnGraph p q g (f.walk s x) → x ∈ R := by
  have hr : row F p ≠ 0 := fun h => hn (by simp [wedge,h])
  have hh := A.three_level hc hp hr
  obtain ⟨σ,hσ,hs⟩ := hc
  have he := A.graph_rises hp hq hn hg hs (by rcases hσ with h|h <;> simp [h])
  filter_upwards [he,hh,f.walk_composed hp.analytic] with s h hm ht
  let S := {x ∈ Icc 0 (f.duration s) | OnGraph p q g (f.walk s x)}
  obtain ⟨R,hr,hr'⟩ := hm.between S (fun _ hx => hx.1) (fun _ hx _ hy hxy =>
    h.between ht hx.1.1 hy.1.2 hxy hx.2 hy.2)
  exact ⟨R,hr,fun x hx hh => hr' ⟨hx,hh⟩⟩

end Scene
end Hierarchy.Family
end STLC3
