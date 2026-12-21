/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector

/-- A nonnegative rational exponent, without a coprimality requirement. -/
structure Power where
  n : ℕ
  d : ℕ
  pos : 0 < d
deriving DecidableEq

def Power.nat (n : ℕ) : Power := ⟨n,1,one_pos⟩

end FastSector

namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

open FastSector
variable {ν : Power} {σ : ℝ}


def ratio (V : View H) (ν : Power) (Q : ℝ → State) :=
  along tiny fun s => powerRatio V.x V.y ν.d ν.n (Q s)

lemma ratio_congr (V : View H) (ν : Power) (he : ∀ᶠ s in tiny, Q s = P s) :
    ratio V ν Q = ratio V ν P := along_eq.mpr (he.mono fun s hs => by rw [hs])

def OrderedPowers (f : Family B D F i X univ K) (V : View H) (σ : ℝ) :=
  ∀ (ν : Power) (c : ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), f.ComparePower s V.x V.y ν.d ν.n σ c

theorem ordered {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common) (V : View H) :
    ∃ σ, σ ≠ 0 ∧ OrderedPowers f V σ := by
  obtain ⟨σ,hσ,hr⟩ := A.all_powers hc V.first V.second V.oriented
  exact ⟨σ,hσ,fun ν => hr ν.d ν.pos ν.n⟩

namespace Window
variable {h} (W : h.Window V l r)
include W

lemma ratio_pos (hq : h.Inside l r Q) (ν : Power) : 0 < ratio V ν Q := by
  refine along_pos.mpr ?_
  filter_upwards [W.positive hq] with s hs
  exact div_pos hs.2 (pow_pos (root_pos _ hs.1) _)

lemma compares (ho : OrderedPowers f V σ) (hu : h.AtTime l r u) (hv : h.AtTime l r v)
    (he : ∀ᶠ s in tiny, u s ≤ v s) (ν : Power) :
    Compares σ (ratio V ν (pointTime f u)) (ratio V ν (pointTime f v)) := by
  intro c
  rw [ratio,ratio,← along_const,← along_const,← along_sub,← along_sub,
    ← along_mul,← along_mul,along_nn,along_nn]
  intro hc
  filter_upwards [hc,W.fits,(ho ν c).filter_mono tiny_le,he,hu,hv,W.time hu,W.time hv]
    with s hs hf ht hle h₁ h₂ h₃ h₄
  rcases hle.eq_or_lt with he|he
  · simp only [pointTime] at hs ⊢
    rwa [← he]
  refine (ht _ _ h₃.1.le he h₄.2 ?_ hs).le
  intro t hh
  exact (hf.pos _ (mem_image_of_mem _ (Icc_subset_Icc h₁.1 h₂.2 hh))).1

lemma between (ho : OrderedPowers f V σ) (hs : σ ≠ 0) (hq : h.Inside l r Q)
    (he : rank (ratio V ν (pointTime f (h.markTime l))) =
      rank (ratio V ν (pointTime f (h.markTime r)))) :
    rank (ratio V ν (pointTime f (h.markTime l))) = rank (ratio V ν Q) := by
  obtain ⟨u,hu,hu'⟩ := hq.lift
  rw [← ratio_congr V ν hu']
  exact Compares.middle hs (W.ratio_pos W.before.inside _).le (W.ratio_pos hu.inside _).le
    (W.ratio_pos W.after.inside _).le
    (W.compares ho W.before hu (hu.mono fun _ h => h.1) _)
    (W.compares ho hu W.after (hu.mono fun _ h => h.2) _) he

end Window
end Node
end Hierarchy.Family
end STLC3
