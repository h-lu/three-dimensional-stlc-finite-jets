/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RepeatedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable {M J : Value tiny} {δ : ℝ}

variable [Fintype κ] {q : κ ⊕ Option κ}


section Definitions
variable (B : Portion κ n) (m : ℕ) (A : κ → ℝ) (D : ℝ → ℝ)
    (x : Place n (Value tiny)) (q : κ ⊕ Option κ)

def readVector (s : ℝ) := B.W m A D s 0 (B.time x s)
def lengthAt := mag tiny (B.readVector m A D x)
def coord := along tiny (fun s => B.readVector m A D x s q)
def ray := along tiny (fun s => IntervalChain.unit (B.readVector m A D x s) q)

lemma coord_bound : |B.coord m A D x q| ≤ B.lengthAt m A D x := by
  rw [coord,← along_abs]
  exact along_le.mpr (Eventually.of_forall fun _ => vec_coord _ _)

lemma ray_eq : B.ray m A D x q = B.coord m A D x q/B.lengthAt m A D x := by
  apply along_eq.mpr
  refine Eventually.of_forall fun s => ?_
  change ‖B.readVector m A D x s‖⁻¹ * (B.readVector m A D x s q) =
    B.readVector m A D x s q/‖B.readVector m A D x s‖
  rw [div_eq_inv_mul]

lemma bottom : B.coord m A D x (.inr none) = B.fare D/along tiny B.ε := rfl

end Definitions

namespace Limits
variable (h : B.Limits m A D)
include h

lemma high (r : κ) (x : Place n (Value tiny)) :
    B.coord m A D x (.inl r) = B.firstAt r x/scalar tiny (A r) := by
  have hh := h.positive.stitched_value (f := B.signal r 0)
    (h.connected.mono fun _ hs => hs.signal r 0) x
  exact congrArg (fun z => z/scalar tiny (A r)) hh

lemma low (r : κ) (x : Place n (Value tiny)) :
    B.coord m A D x (.inr (some r)) = B.priceAt r x/along tiny B.ε := by
  have hh := h.positive.stitched_value (f := B.payment r)
    (h.connected.mono fun _ hs => hs.payment r) x
  exact congrArg (fun z => z/along tiny B.ε) hh

omit [Fintype κ] in
lemma fare_pos (i : Fin n) : 0 < B.fare D :=
  mul_pos (h.segments i).start.core.pos (h.segments i).start.positive

lemma length_pos (x : Place n (Value tiny)) : 0 < B.lengthAt m A D x := by
  have he := B.coord_bound m A D x (.inr none)
  rw [bottom] at he
  exact (abs_pos.mpr (div_pos (h.fare_pos x.slot) (h.root x.slot).1).ne').trans_le he

lemma ray_bound (x : Place n (Value tiny)) (q : κ ⊕ Option κ) : |B.ray m A D x q| ≤ 1 := by
  rw [ray_eq,abs_div,abs_of_pos (h.length_pos x),div_le_one (h.length_pos x)]
  exact B.coord_bound ..

lemma ray_lower (x : Place n (Value tiny)) :
    ∃ q, 1 ≤ (Fintype.card (κ ⊕ Option κ) : Value tiny) * |B.ray m A D x q| := by
  let _ : Nonempty (κ ⊕ Option κ) := ⟨.inr none⟩
  have he : ∀ᶠ s in tiny, ∃ q, 1 ≤ (Fintype.card (κ ⊕ Option κ):ℝ) *
      |IntervalChain.unit (B.readVector m A D x s) q| := by
    filter_upwards [along_pos.mp (h.length_pos x)] with s hs
    obtain ⟨q,hq⟩ := vec_lower (IntervalChain.unit (B.readVector m A D x s))
    rw [unit_norm (norm_pos_iff.mp hs)] at hq
    exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := Ultrafilter.eventually_exists_iff.mp he
  refine ⟨q,?_⟩
  rw [ray,← along_abs,← along_nat,← along_mul,← along_one tiny,along_le]
  exact hq

end Limits
end Portion
end Transport
end STLC3
