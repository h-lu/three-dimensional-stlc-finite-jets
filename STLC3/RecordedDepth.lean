/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Recorded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param Tame
variable {B D n m : ℕ} {θ p : Times n} {h : Times D} {K c s ε : ℝ}
    {d : Fin D} {y : Fin D → ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0}
    {i : Fin n → Label m} {j : Label m} {P : Depot X} {Q : Depot Y} {v : Values n}


def AvailablePair (B : ℕ) (d : Fin D) (P : Depot X) (Q : Depot Y)
    (F : Frame) (i : Fin n → Label m) (b : ℝ≥0) (c : ℝ) (θ : Times n) (h : Times D) (s : ℝ) :=
  ∃ j v, ‖v.2.2.1‖ ≤ b ∧ Evidence B d F i X j univ θ h v s ∧
    recorded B P Q F b i j c θ h v s

theorem available_pair (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) (hθ : θ ∈ Box K n) (hh : Valid h) :
    ∃ d : Fin D, AvailablePair B d P Q F i b c θ h (h d) := by
  have hp := factors hθ hh B
  obtain ⟨j,hj⟩ := rescaled hθ hh B ha
  have ht := (trial_factors (F := F) (n := n) X hK).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hs : ∀ᶠ η in 𝓝 (0:ℝ), ∀ k, η ≤ h k :=
    eventually_all.mpr (fun k => ge_mem_nhds (hh k).1)
  obtain ⟨η,⟨hη,hf⟩,he,h₁⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (pow_pos (hh.floor_pos n) 2))).and
      (ht.and (hs.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,hL,hu,hw⟩ := hj η hη
  have h₀ := he hp hu
  obtain ⟨δ,hδ⟩ := h₀.valid
  obtain ⟨d,hd⟩ := at_depth hB hD ((plan_letters _ _ _).trans hi)
    h₀.efficient hδ.pos h₀.uncovered
  exact ⟨d,j,v,hL,⟨mem_univ _,hu.price.2.trans hf,hd,hu.change
    ⟨hu.price.1,hu.price.2.trans_le (h₁ d)⟩ (fun _ => rfl) hp.1 (h₁ d)⟩,hw.raise hη (h₁ d)⟩

def AbundantPair (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (P : Depot X) (Q : Depot Y)
    (F : Frame) (i : Fin n → Label m) (j : Label m) (b : ℝ≥0) (c : ℝ) (θ : Times n) :=
  ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ h v, Layers d y h s ∧ ‖v.2.2.1‖ ≤ b ∧
    Evidence B d F i X j univ θ h v s ∧ recorded B P Q F b i j c θ h v s

theorem abundant_pair (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : P.AllOffers Q F b i c)
    (hK : 1 ≤ K) :
    ∃ (d : Fin D) (y : Fin D → ℕ) (j : Label m),
      Large {θ ∈ Box K n | AbundantPair B d y P Q F i j b c θ} := by
  let R := fun θ d (x : Fin D → ℕ) =>
    AvailablePair B d P Q F i b c θ (reciprocal x) (reciprocal x d)
  obtain ⟨d,y,hl⟩ := common_depth (R := R) (box_large hK n)
    (fun θ hθ x => available_pair hB hD hi ha hK hθ (valid_reciprocal x))
  obtain ⟨j,hj⟩ := hl.choose (R := fun θ j => AbundantPair B d y P Q F i j b c θ) fun θ hp => by
    unfold AbundantPair
    rw [← frequently_exists]
    have hh := Tail.frequently (P := AvailablePair B d P Q F i b c θ) d y hp.2
    apply hh.mono
    rintro s ⟨u,hu,j,v,hv,he⟩
    exact ⟨j,u,v,hu,hv,he⟩
  exact ⟨d,y,j,hj.mono (fun _ hp => ⟨hp.1.1,hp.2⟩)⟩

end Hierarchy
end STLC3
