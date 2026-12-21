/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerLimit

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param

variable {B D n m : ℕ} {θ p : Times n} {h : Times D} {K : ℝ} {d : Fin D}
    {X : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m} {j : Label m} {Q : Set State}

def Evidence (B : ℕ) (d : Fin D) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (Q : Set State) (θ : Times n) (h : Times D)
    (v : Values n) (s : ℝ) :=
  v.2.1 ∈ Q ∧ v.1 < (floorPrice n h)^2 ∧
    AtDepth B d (plan i (prices B θ h) v.2.2.2) ∧
    Trial F i X j v.1 (prices B θ h) v.2.1 v.2.2.1 v.2.2.2 s

def Available (B : ℕ) (d : Fin D) (F : Frame) (i : Fin n → Label m)
    (X : System m) (b : ℝ≥0) (Q : Set State) (θ : Times n) (h : Times D) (s : ℝ) :=
  ∃ j v, ‖v.2.2.1‖ ≤ b ∧ Evidence B d F i X j Q θ h v s

theorem available (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : AllPrices F i X b Q)
    (hK : 1 ≤ K) (hθ : θ ∈ Box K n) (hh : Valid h) :
    ∃ d : Fin D, Available B d F i X b Q θ h (h d) := by
  have hp := factors hθ hh B
  obtain ⟨j,hj⟩ := ha _ hp.1
  have ht := (trial_factors (F := F) (n := n) X hK).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hs : ∀ᶠ η in 𝓝 (0:ℝ), ∀ k, η ≤ h k :=
    eventually_all.mpr (fun k => ge_mem_nhds (hh k).1)
  obtain ⟨η,⟨hη,hf⟩,he,h₁⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (pow_pos (hh.floor_pos n) 2))).and
      (ht.and (hs.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨l,q,L,t,hq,hL,hu⟩ := hj η hη
  have h₀ := he hp hu
  obtain ⟨δ,hδ⟩ := h₀.valid
  obtain ⟨d,hd⟩ := at_depth hB hD ((plan_letters _ _ _).trans hi)
    h₀.efficient hδ.pos h₀.uncovered
  exact ⟨d,j,(l,q,L,t),hL,hq,hu.price.2.trans hf,hd,hu.change
    ⟨hu.price.1,hu.price.2.trans_le (h₁ d)⟩ (fun _ => rfl) hp.1 (h₁ d)⟩

def Abundant (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (b : ℝ≥0) (Q : Set State) (θ : Times n) :=
  ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ h v, Layers d y h s ∧ ‖v.2.2.1‖ ≤ b ∧
    Evidence B d F i X j Q θ h v s

theorem abundant (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (ha : AllPrices F i X b Q) (hK : 1 ≤ K) :
    ∃ (d : Fin D) (y : Fin D → ℕ) (j : Label m),
      Large {θ ∈ Box K n | Abundant B d y F i X j b Q θ} := by
  let R := fun θ d (x : Fin D → ℕ) =>
    Available B d F i X b Q θ (reciprocal x) (reciprocal x d)
  obtain ⟨d,y,hl⟩ := common_depth (R := R) (box_large hK n)
    (fun θ hθ x => available hB hD hi ha hK hθ (valid_reciprocal x))
  obtain ⟨j,hj⟩ := hl.choose (R := fun θ j => Abundant B d y F i X j b Q θ) fun θ hp => by
    unfold Abundant
    rw [← frequently_exists]
    have hh := Tail.frequently (P := Available B d F i X b Q θ) d y hp.2
    apply hh.mono
    rintro s ⟨u,hu,j,v,hv,he⟩
    exact ⟨j,u,v,hu,hv,he⟩
  exact ⟨d,y,j,hj.mono (fun _ hp => ⟨hp.1.1,hp.2⟩)⟩

end Hierarchy
end STLC3
