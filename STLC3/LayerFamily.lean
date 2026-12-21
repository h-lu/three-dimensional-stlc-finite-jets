/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerGerm

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param

variable {B D n m k : ℕ} {p : Times n} {d : Fin D} {y : Fin D → ℕ} {K : ℝ}
    {X : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m} {j : Label m} {Q : Set State}

/-- A single open parameter germ for all layers, durations and the
terminal normal, with the stopping depth already fixed. -/
structure Family (B D : ℕ) (F : Frame) (i : Fin n → Label m)
    (X : System m) (Q : Set State) (K : ℝ) where
  theta : Times n
  box : theta ∈ Box K n
  lower : 1 ≤ K
  letter : Label m
  depth : Fin D
  frozen : Fin D → ℕ
  exponent : ℕ
  data : Times n × ℝ → Unknown D n
  germ : Germ B depth frozen F i X letter Q theta exponent data
  orders : ∀ r, Vanishing (fun z => (data z).2.2.2.2 r) theta
  basic : PositiveOrder (fun z => (data z).2.1) theta
  levels : ∀ r, depth ≤ r → PositiveOrder (fun z => (data z).1 r) theta

theorem make (hK : 1 ≤ K) (hq : FiniteTest (fun x => x ∈ Q))
    (hl : Large {θ ∈ Box K n | Abundant B d y F i X j b Q θ}) :
    Nonempty (Family B D F i X Q K) := by
  obtain ⟨T,hT,hs,k,γ,h⟩ := Hierarchy.select hl hq (fun _ hp => hp.2)
  have h₁ := unit_form hs (fun p hp => (h p hp).price)
  have h₂ := unit_form_all (g := fun r z => (γ z).2.2.2.2 r) h₁
    (fun p hp r => component (h p hp.1).duration r)
  have h₃ := unit_form_all (g := fun r z => (γ z).1 r) h₂
    (fun p hp r => component (h p hp.1.1).layers r)
  obtain ⟨p,⟨⟨hp,hu⟩,ht⟩,hh⟩ := h₃.exists
  have hg := h p hp
  have h₀ := hg.line.mono (fun _ hs => hs.2.2.2.2.price.1)
  refine ⟨⟨p,(hT hp).1,hK,j,d,y,k,γ,hg,?_,
    (hu.vanish hg.price_zero (h₀.mono fun _ h => h.le)).positive h₀.frequently,?_⟩⟩
  · intro r
    exact (ht r).vanish (by rw [hg.duration_zero]; rfl)
      (hg.line.mono (fun _ hs => hs.2.2.2.2.critical.pos r))
  intro r hr
  have he := hg.line.mono (fun _ hs => (hs.1.1 r).1)
  exact ((hh r).vanish (by simp [hg.layers_zero,base,not_lt_of_ge hr])
    (he.mono (fun _ hs => hs.le))).positive he.frequently

theorem family (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : AllPrices F i X b Q)
    (hq : FiniteTest (fun x => x ∈ Q)) (hK : 1 ≤ K) :
    Nonempty (Family B D F i X Q K) := by
  obtain ⟨d,y,j,hl⟩ := abundant hB hD hi ha hK
  exact make hK hq hl

theorem family_origin (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (hB : 2 ≤ B*B) (hK : 1 ≤ K)
    (hD : (alphabet m).length = D) (hi : List.ofFn i = tree (B*B) (alphabet m)) :
    Nonempty (Family B D F i X {0} K) ∨
      Nonempty (Family B D F.flip i X.opposite {0} K) := by
  have hq : FiniteTest (fun x : State => x ∈ ({0} : Set State)) :=
    FiniteTest.vector_eq analyticAt_id analyticAt_const
  rcases all_prices_origin ho hX hf hst one_pos i with h|h
  · exact Or.inl (family hB hD hi h hq hK)
  · exact Or.inr (family hB hD hi h hq hK)

end Hierarchy
end STLC3
