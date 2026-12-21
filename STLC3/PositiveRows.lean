/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

variable {D : ℝ → ℝ}

open IntervalChain
variable {a₀ y T ε θ m : ℝ → ℝ} {A : κ → ℝ}

namespace PositiveRun
variable (H : B.PositiveRun Y d D n a₀)


lemma derivatives (hA : ∀ i, 0 < A i) (he : 0 < along tiny ε) (hs : along tiny ε ≲ₐ 1)
    (hk : k < n+2) (hy : along tiny y ∈ Icc (along tiny a₀) (along tiny H.stop))
    (hh : History (H.rows A ε) k y m) (i : κ) :
    along tiny (fun s => deriv (H.P s i) (y s)) ≲ₐ along tiny m := by
  have hw := hs.bounded (along tiny m)
  have hp (r) := Dominated.abs_left.mpr ((hh.P_bound r he).trans hw)
  have hz (r) := Dominated.abs_left.mpr (hh.Z_bound r (hA r) hk (Nat.zero_le k))
  exact (H.pay_bound i hy).take (((hp i).add (hz i)).add (hz _))
    ((hp _).add ((hh.fee he).trans hw))

lemma estimates [Finite κ] (hA : ∀ i, 0 < A i) (ht : 0 < along tiny T)
    (he : 0 < along tiny ε) (hs : along tiny ε ≲ₐ 1)
    (hh : along tiny θ > 0) (hw : along tiny ε ≪ₐ along tiny θ)
    (heq : along tiny ε * along tiny ε = along tiny T)
    (hσ : along tiny T ≲ₐ along tiny B.σ) :
    ∀ᶠ s in tiny, Rows (H.rows A ε s) (n+2) (H.α s) (θ s/T s) (a₀ s) (H.stop s) := by
  apply Rows.of_scale ht hh hw
  · filter_upwards [H.valid] with s hv
    refine ⟨hv.width,hv.integral _,fun x hx => hv.nn (B.fraction_mem _ _ hv.pos hx),
      fun i => weighted_stop n A H.Z H.P H.ζ ε s i,?_⟩
    intro i j hj x hx
    exact weighted_base (fun r l _ => (H.analytic s hv hx r).2 l)
      (fun r => (H.analytic s hv hx r).1) _ _ _ i hj
  intro i j hj t M hy hm
  have he' : along tiny T ≲ₐ along tiny ε := by
    rw [← heq]
    exact hs.bounded _
  exact weighted_rate hA he heq hj
    (fun r => H.rate r hj hy hA he he' hσ hm)
    (H.derivatives hA he hs hj hy hm) i

end PositiveRun
end Slot
end Transport
end STLC3
