/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotRatio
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

/-- The chosen side of the price construction. The inserted menu and
number of extra slots are fixed before selecting the optimizing family. -/
structure Scene (f : Family B D F i X univ K) (b : ℝ≥0) (α μ : ℝ) (R : Move) (k : ℕ) where
  leftMenu : Move
  rightMenu : Move
  stage : Stage F X X.opposite α leftMenu rightMenu n n
  c : ℝ
  actual : f.Realizes stage.left stage.right b c
  law : f.PriceLaw
  pos : 0 < c
  width : 0 < b
  groups : 0 < B
  penalty : α ≤ b
  orientation : F.Oriented X
  rest : X.drift 0 = 0
  pieces : Pieces X F.Z μ R
  reserve : stage.Reserved ((options X F.Z μ R).many (k+1))

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)

def Carries (T : ℝ) (S U : ℝ → Set State) :=
  A.stage.left.T = T ∧ A.stage.right.T = T ∧
  S T ×ˢ {0} ⊆ A.stage.left.S ∧ U T ×ˢ {0} ⊆ A.stage.right.S

theorem pack {G : Stage F X Y α M N n n} (hy : Y = X.opposite)
    (h : f.Realizes G.left G.right b c) (hl : f.PriceLaw)
    (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) (ha : α ≤ b)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hm : Pieces X F.Z μ R)
    (hr : G.Reserved ((options X F.Z μ R).many (k+1)))
    (h₁ : G.left.T = T) (h₂ : G.right.T = T)
    (hs : S T ×ˢ {0} ⊆ G.left.S) (hu : U T ×ˢ {0} ⊆ G.right.S) :
    ∃ A : f.Scene b α μ R k, A.Carries T S U := by
  subst Y
  exact ⟨⟨M,N,G,c,h,hl,hc,hb,hB,ha,ho,hX,hm,hr⟩,h₁,h₂,hs,hu⟩

theorem forced (ho : F.Oriented X) (hX : X.drift 0 = 0) (hst : X.STLC) (hf : ¬X.PowerBall)
    (hp : 0 < α) (ha : α ≤ (b:ℝ)/2) (hb : 0 < b)
    (hs : X.Sources S) (hu : X.opposite.Sources U) (hS : Initial S) (hU : Initial U)
    (hm : Pieces X F.Z μ R) (hn : Pieces X.opposite (-F.Z) μ R')
    (hB : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (hi : List.ofFn i = tree (B*B) (alphabet m)) (hK : 1 ≤ K) (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∃ (f : Family B D F i X univ K) (A : f.Scene b α μ R k), A.Carries t S U) ∨
      ∃ (f : Family B D F.flip i X.opposite univ K) (A : f.Scene b α μ R' k),
        A.Carries t U S := by
  have hB' : 0 < B := Nat.pos_of_ne_zero fun h => by simp [h] at hB
  have ha' : α ≤ b := by linarith
  filter_upwards [Stage.with_reserve ho hX hf hp hs hu hS hU hm hn n (k+1)] with t ht
  obtain ⟨G,hl,hr,_,_,hl',hr',hg,hg'⟩ := ht
  rcases priced_either G ha hb hst hB hD hi hK with ⟨f,h,hf⟩|⟨f,h,hf⟩
  · exact .inl ⟨f,pack (G := G) rfl h hf (G.margin_pos hb) hb hB' ha' ho hX hm hg
      hl hr hl' hr'⟩
  have hz : X.opposite.drift 0 = 0 := by simp [System.opposite,hX]
  exact .inr ⟨f,pack (G := G.flip) X.opposite_opposite.symm h hf (G.margin_pos hb)
    hb hB' ha' ho.flip hz hn hg' hr hl hr' hl'⟩

include A
lemma arc (w : f.Visit) : Nonempty (RadialArc w.plane) :=
  w.arc A.actual A.pos A.width A.groups

lemma crossing {w : f.Visit} {l : Label m} (hn : w.Negative (X.vertex l)) :
    w.Crossing (X.vertex l) (80*b) :=
  hn.crossing A.actual A.pos A.width A.groups A.penalty A.orientation A.rest A.pieces A.reserve

end Scene
end Hierarchy.Family
end STLC3
