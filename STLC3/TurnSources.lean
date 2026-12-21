/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius

open Singular MonotoneChart.Channel
variable {H₀ A₀ : ℝ → ℝ}

def TestSources (L : Atlas F X b) (T : ℝ) (S U : ℝ → Set State) :=
  ∀ a d : ℝ, ∀ Q, (FastTest F X b Q ∨ L.Far Q) →
      (∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S T, 0 < F.gain a x (Q s)) ∨
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ U T, 0 < F.gain d (Q s) x

lemma TestSources.enlarge {L : Atlas F X b} {S' U' : ℝ → Set State}
    (h : TestSources L T S U) (hs : S T ⊆ S' T) (hu : U T ⊆ U' T) : TestSources L T S' U' :=
  fun a d Q he => (h a d Q he).imp
    (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨hs hx.1,hx.2⟩)
    (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨hu hx.1,hx.2⟩)

theorem sides (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (L : Atlas F X b) (L' : Atlas F.flip X.opposite b) :
    ∃ (S : X.Supply) (U : X.opposite.Supply), ∀ᶠ T in 𝓝[>] (0:ℝ),
      TestSources L T S.sets U.sets ∧ TestSources L' T U.sets S.sets := by
  have hz : X.opposite.drift 0 = 0 := by simp [System.opposite,hX]
  obtain ⟨S,U,h⟩ := (fast_pairs ho hX b.coe_nonneg).union L.excludes
  obtain ⟨V,W,h'⟩ := (fast_pairs ho.flip hz b.coe_nonneg).union L'.excludes
  let W' : X.Supply := ⟨W.sets,by simpa only [opposite_opposite] using W.sources,W.initial⟩
  refine ⟨S.union W',U.union V,?_⟩
  filter_upwards [h,h'] with T h₁ h₂
  exact ⟨TestSources.enlarge (L := L) (S := S.sets) (U := U.sets) h₁
    subset_union_left subset_union_left,
    TestSources.enlarge (L := L') (S := V.sets) (U := W.sets) h₂
      subset_union_right subset_union_right⟩

/-- A complete selected word with common orientation, including
the uncut optimizer and its price data. -/
def Turning (B D : ℕ) (F : Frame) (i : Fin n → Label m) (X : System m)
    (K : ℝ) (b : ℝ≥0) (α μ : ℝ) (k : ℕ) :=
  ∃ (R : Move) (f : Family B D F i X univ K),
    Nonempty (f.Scene b α μ R k) ∧ f.Common

theorem turning (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hst : X.STLC) (hf : ¬X.PowerBall)
    (hp : 0 < α) (ha : α ≤ (b:ℝ)/2) (hb : 0 < b)
    (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (hK : 1 ≤ K)
    (μ : ℝ) (hk : 2 ≤ k) :
    Turning B D F i X K b α μ k ∨ Turning B D F.flip i X.opposite K b α μ k := by
  have hz : X.opposite.drift 0 = 0 := by simp [System.opposite,hX]
  obtain ⟨L,hL⟩ := Atlas.straight ho hX b.coe_nonneg
  obtain ⟨J,hJ⟩ := Atlas.straight ho.flip hz b.coe_nonneg
  obtain ⟨R,hR,hr⟩ := TurnMenu.exists_of (b := b) hL μ
  obtain ⟨M,hM,hm⟩ := TurnMenu.exists_of (b := b) hJ μ
  obtain ⟨S,U,hs⟩ := sides ho hX L J
  have hh := Scene.forced ho hX hst hf hp ha hb S.sources U.sources S.initial U.initial
    hR hM hB hD hi hK k
  obtain ⟨t,⟨ht,ht'⟩,h⟩ := (hs.and hh).exists
  rcases h with ⟨f,A,hc⟩|⟨f,A,hc⟩
  · exact .inl ⟨R,f,⟨A⟩,hr.common A hk hp.le (A.excluded hc ht)⟩
  exact .inr ⟨M,f,⟨A⟩,hm.common A hk hp.le (A.excluded hc ht')⟩

end Hierarchy.Family
end STLC3
