/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplacePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {M T : Value tiny} {θ : ℝ → ℝ} {d₀ : ℝ → State} {q : ℝ → Times n}

variable {J : Individual C (i x)}


structure Spare (i : Fin n → Label m) (V : View H) (y x : Fin n) where
  p : Fin n
  q : Fin n
  w : Fin n
  start : y < p
  left : p < q
  right : q < w
  stop : w < x
  label₁ : i p = V.ref.val
  label₂ : i q = i x
  label₃ : i w = V.ref.val

namespace Spare
variable (G : Spare i V y x)

def triple (a b c : ℝ) : Times n := padded G.p G.w a (b • unit G.q) c

lemma order : G.p < G.w := G.left.trans G.right

lemma center (b : ℝ) : Supported G.p G.w (b • unit G.q) := by
  intro k hk
  have hn : k ≠ G.q := fun he => hk (he.symm ▸ show G.q ∈ Ioo G.p G.w from ⟨G.left,G.right⟩)
  simp [unit_apply,hn]

lemma support (he : x < z) (a b c : ℝ) : Supported y z (G.triple a b c) := by
  intro k hk
  rcases le_or_gt k y with hl|hl
  · exact padded_left G.order (G.center b) _ _ (hl.trans_lt G.start)
  have hr : z ≤ k := le_of_not_gt fun h => hk ⟨hl,h⟩
  exact padded_right G.order (G.center b) _ _ ((G.stop.trans he).trans_le hr)

lemma nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ G.triple a b c := by
  have hu (j : Fin n) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t • unit j := by
    intro k
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,unit_apply]
    exact mul_nonneg ht (ite_nonneg zero_le_one le_rfl)
  exact add_nonneg (add_nonneg (hu _ _ ha) (hu _ _ hb)) (hu _ _ hc)

lemma limit {a b c : ℝ → ℝ}
    (ha : along tiny a ≪ₐ 1) (hb : along tiny b ≪ₐ 1) (hc : along tiny c ≪ₐ 1) :
    Tendsto (fun s => G.triple (a s) (b s) (c s)) tiny (𝓝 0) := by
  simpa only [zero_smul,zero_add] using!
    (((infinitesimal.mp ha).smul_const (unit G.p)).add
      ((infinitesimal.mp hb).smul_const (unit G.q))).add
      ((infinitesimal.mp hc).smul_const (unit G.w))

lemma cost (f : Family B D F i X univ K) (a b c : ℝ → ℝ) :
    f.levy (fun s => G.triple (a s) (b s) (c s)) =
      f.slotCharge G.p*along tiny a + f.slotCharge G.q*along tiny b +
      f.slotCharge G.w*along tiny c := by
  simp only [levy,triple,padded,add_charge,one_charge,along_add,along_mul]
  rfl

end Spare
end Hierarchy.Family

end STLC3
