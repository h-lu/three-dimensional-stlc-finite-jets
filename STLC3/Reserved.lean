/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StageExists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System
variable {m : ℕ} {X : System m} {F : Frame} {a c t δ : ℝ} {B : X.Region}
    {b : ℝ≥0} {M N : System.Move} {n k : ℕ} {S U : Set (State × ℝ)}
    {x y : State} {p : Plane} {s r : State × ℝ} {w u v : Plan m}
    {D : PriceData X} {J : PriceData X.opposite}

variable {γ : ℝ → Plane} {C η ε l α q : ℝ} {j : Label m}

variable {U₁ U₂ : ℝ → Set State} {M₁ M₂ : Move} {μ : ℝ} {L Z : Axis}

variable {Y : System m} {P : Depot X} {Q : Depot Y} {L₁ L₂ : Layout m}


namespace Stage
open System.Cut
variable {j' l' : ℕ}

/-- Restrict optimization lengths while retaining the larger menus for comparisons. -/
def shorten (G : Stage F X Y a M N j' l') (hn : n ≤ j') (hk : k ≤ l') :
    Stage F X Y a M N n k :=
  ⟨G.left,G.right,G.time,G.first,G.last,
    fun _ _ _ _ h hw => G.forward h (hw.trans hn),fun _ _ _ _ h hw => G.backward h (hw.trans hk),G.penalty,G.cut⟩

def Reserved (G : Stage F X Y a M N n k) (R : Move) :=
  ∀ ⦃u v : Plan m⦄ ⦃x y : State⦄,
    u.Fits G.left.B G.left.δ x → u.length ≤ n → u.time ≤ G.left.T →
    v.Fits G.left.B G.left.δ y → v.length ≤ n → v.time ≤ G.left.T →
    R (G.left.T,u.finish X x,y) → M (G.left.T,x,v.finish X y)

lemma reserved (G : Stage F X Y a (M.many (n+j'+n)) N n k)
    (hm : (M.many n).Lists X n) : G.Reserved (M.many j') := by
  intro u v x y hu hlu htu hv hlv htv hr
  exact Move.many_add (Move.many_add (hm hu hlu _ ⟨htu,G.left.small⟩) hr)
    (hm hv hlv _ ⟨htv,G.left.small⟩)

theorem with_reserve (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (ha : 0 < a) (hs : X.Sources U₁) (hu : X.opposite.Sources U₂)
    (hi : Initial U₁) (hj : Initial U₂)
    (hm : Pieces X F.Z μ M) (hn : Pieces X.opposite (-F.Z) μ N) (n k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ G : Stage F X X.opposite a
          ((options X F.Z μ M).many (n+k+n))
          ((options X.opposite (-F.Z) μ N).many (n+k+n)) n n,
        G.left.T = t ∧ G.right.T = t ∧ G.left.B = X.region ∧ G.right.B = X.opposite.region ∧
        U₁ t ×ˢ {0} ⊆ G.left.S ∧ U₂ t ×ˢ {0} ⊆ G.right.S ∧
        G.Reserved ((options X F.Z μ M).many k) ∧
        G.flip.Reserved ((options X.opposite (-F.Z) μ N).many k) := by
  filter_upwards [Stage.uniform ho hX hf ha hs hu hi hj hm hn (n+k+n) (n+k+n)]
    with t ht
  obtain ⟨H,hl,hr,hB,hC,h₁,h₂⟩ := ht
  have he : n ≤ n+k+n := by omega
  let G := H.shorten he he
  exact ⟨G,hl,hr,hB,hC,h₁,h₂,G.reserved (options_lists _ _ _ _ _),
    G.flip.reserved (options_lists _ _ _ _ _)⟩

end Stage
end STLC3
