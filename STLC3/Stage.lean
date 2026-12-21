/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CutCases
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

/-- All data fixed before assigning any positive time prices. Extra
source sets and inserted profiles are parameters of the construction. -/
structure Stage (F : Frame) (X Y : System m) (a : ℝ) (M N : Move) (n k : ℕ) where
  left : Depot X
  right : Depot Y
  time : left.T = right.T
  first : X.paths 1 left.T ×ˢ {0} ⊆ left.S
  last : Y.paths 1 right.T ×ˢ {0} ⊆ right.S
  forward : M.Lists X n
  backward : N.Lists Y k
  penalty : 0 < a
  cut : F.CutBounds a left.T left.S right.S M N

namespace Stage
variable (H : Stage F X Y a M N n k)

def flip : Stage F.flip Y X a N M k n :=
  ⟨H.right,H.left,H.time.symm,H.last,H.first,H.backward,H.forward,H.penalty,
    H.time ▸ H.cut.flip⟩

def margin (b : ℝ≥0) := min ((b:ℝ)/2) H.cut.c

lemma margin_pos (hb : 0 < b) : 0 < H.margin b :=
  lt_min (half_pos (show 0 < (b:ℝ) from hb)) H.cut.pos

lemma protected_left (h₁ : ∀ i ∈ L₁, 1 ≤ i.2) (hl : L₁.length ≤ n) :
    (H.left.price L₁ h₁).Protected F a (Prod.fst '' H.right.S) := by
  let D := H.left.price L₁ h₁
  let J := H.right.price [] (by simp)
  rintro s hs w hw hp hw' _ ⟨r,hr,rfl⟩
  have hx := H.forward.apply (D := D) hs hp (hw.trans hl) hw' le_rfl
  have hy := H.backward.hold (D := J) hr
  change N (H.right.T,r.1,r.1) at hy
  rw [← H.time] at hy
  exact (H.cut.compare _ hs _ hr _ _ hx hy).trans
    (neg_nonpos.mpr (mul_nonneg H.cut.pos.le
      (add_nonneg (H.left.weights _ hs) (H.right.weights _ hr))))

lemma avoids (h₁ : ∀ i ∈ L₁, 1 ≤ i.2) (hl : L₁.length ≤ n) (hα : 0 < α) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p l s w}, 0 < l →
      SmallCost F (H.left.price L₁ h₁) b p l α ε s w →
      ∀ {u v}, w.Slice X s.1 u v → 0 < u.time → ∀ q ∈ Icc 0 H.cut.η,
        F.P (u.finish X s.1) ≠ H.cut.arc q :=
  Frame.RestartCut.avoid_small (D := H.left.price L₁ h₁) H.cut.left
    hα H.forward hl H.cut.rate.le

lemma off_origin (h₁ : ∀ i ∈ L₁, 1 ≤ i.2) (hl : L₁.length ≤ n)
    (hw : (H.left.price L₁ h₁).Optimal F b l p s w)
    (hp : 0 < l) (hs : PriceData.Optimal.Light (H.left.price L₁ h₁) F b w)
    (hn : ¬ w.Idle) (g : w.Slice X s.1 u v) : F.P (u.finish X s.1) ≠ 0 :=
  (H.protected_left h₁ hl).off_origin hw hp hs ⟨0,H.right.origin,rfl⟩ hn H.first g

lemma separated (G : Stage F X X.opposite a M N n k)
    (h₁ : ∀ i ∈ L₁, 1 ≤ i.2) (h₂ : ∀ i ∈ L₂, 1 ≤ i.2)
    (hl : L₁.length ≤ n) (hr : L₂.length ≤ k) (hb : a ≤ (b:ℝ)/2) :
    F.Separated (G.left.price L₁ h₁) (G.right.price L₂ h₂) b (G.margin b) :=
  G.cut.compare.separated G.forward G.backward Subset.rfl Subset.rfl
    rfl G.time.symm hl hr G.penalty.le hb

end Stage

end STLC3
