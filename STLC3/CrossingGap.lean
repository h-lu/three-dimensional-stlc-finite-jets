/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectedLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Pack
variable {P : Pack E} {j : Label m}

open Study Study.ContactSequence
variable {A : Study} {f : ℝ → ℝ}

variable [FiniteDimensional ℝ E]

/-- A common order for every transverse letter and all parameter
choices. The crossing and the endpoint can both have errors. -/
theorem crossing_gap (H : ContactSequence A)
    (ha : A.Valid X) (hc : A.Divided) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hd : A.dir ≠ 0)
    (hm : M.Valid X A.frame.Z) (hp : P.Uses M) :
    ∃ n : ℕ, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ j : Label m, (∀ a : ℝ, A.frame.P (X.vertex j 0) ≠ a • A.dir) →
      ∀ p ∈ P.witnesses, r^n < P.cost A X j (((t,r),H.U i r),p) := by
  let B (j : Label m) := ∀ a : ℝ, A.frame.P (X.vertex j 0) ≠ a • A.dir
  have he (j : Label m) : ∀ᶠ n : ℕ in atTop, ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ᶠ r in 𝓝[>] (0:ℝ), B j → ∀ p ∈ P.witnesses, r^n < P.cost A X j (((t,r),H.U i r),p) := by
    by_cases h : B j
    · obtain ⟨n,hn⟩ := not_forall.mp (no_close H ha hc ho hX hfail hd h hm hp)
      filter_upwards [eventually_ge_atTop n] with k hk
      filter_upwards [not_frequently.mp hn] with i hi
      filter_upwards [not_frequently.mp hi] with t ht
      filter_upwards [not_frequently.mp ht,Ioo_mem_nhdsGT one_pos] with r hr hu _ p hp
      exact (pow_le_pow_of_le_one hu.1.le hu.2.le hk).trans_lt
        (lt_of_not_ge fun he => hr ⟨p,hp,he⟩)
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ hh => (h hh).elim
  obtain ⟨n,hn⟩ := (eventually_all.mpr he).exists
  refine ⟨n,?_⟩
  filter_upwards [eventually_all.mpr hn] with i hi
  filter_upwards [eventually_all.mpr hi] with t ht
  exact eventually_all.mpr ht

end Pack
end System
end STLC3
