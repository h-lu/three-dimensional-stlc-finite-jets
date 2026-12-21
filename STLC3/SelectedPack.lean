/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedPiece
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

structure Selected (P : Pack E) where
  act : ℝ → ℝ × Pieces E
  analytic : AnalyticAt ℝ act 0
  zero : (act 0).1 = 0
  mem : (act 0).2 ∈ P.pieces
  ok : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (act s).1 ∧ (act s).2 ∈ P.pieces ∧
    0 < (act s).1*(act s).2.2.1

namespace Selected
variable (S : Selected P)

def use (z : ℝ × ℝ × State) := (S.act z.1,z.2)
def B (X : System m) (j : Label m) : SegmentMap := P.first X j ∘ S.use
def C : SegmentMap := P.last ∘ S.use

lemma head : S.act 0 = (0,(S.act 0).2) := Prod.ext S.zero rfl

lemma analytic_use : AnalyticAt ℝ S.use 0 :=
  (S.analytic.comp_of_eq (analytic_fst (0:ℝ × ℝ × State)) rfl).prod (analytic_snd _)

lemma first : ∀ᶠ z : ℝ × State in 𝓝 0,
    S.B X j (0,z) = X.evolve (corner_cube j) z.1 z.2 := by
  filter_upwards [first_base (X := X) (j := j) S.mem] with z hz
  change P.first X j (S.act 0,z) = _
  rwa [S.head]

lemma last : ∀ᶠ z : ℝ × State in 𝓝 0, S.C (0,z) = z.2 := by
  filter_upwards [last_base S.mem] with z hz
  change P.last (S.act 0,z) = _
  rwa [S.head]

lemma regular_B (X : System m) (j : Label m) : (S.B X j).Regular := by
  refine ⟨(first_analytic (X := X) (j := j) S.mem).comp_of_eq S.analytic_use
    (Prod.ext S.head rfl),?_⟩
  have ht : Tendsto (fun x : State => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (S.first (X := X) (j := j)),X.evolve_zero_time] with x hx h
  exact hx.trans (h (corner_cube j))

lemma regular_C : S.C.Regular := by
  refine ⟨(last_analytic S.mem).comp_of_eq S.analytic_use (Prod.ext S.head rfl),?_⟩
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually S.last

lemma column (X : System m) (j : Label m) :
    (S.B X j).column + S.C.column = X.vertex j 0 := by
  have ht : Tendsto (fun x : ℝ => (x,(0:State))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₁ : HasDerivAt (fun t : ℝ => ((t,(0:State)))) (1,0) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).prodMk (hasFDerivAt_const (0:State) _)).hasDerivAt
  have hh (B : SegmentMap) (hb : B.Regular) :
      HasDerivAt (fun t : ℝ => B (0,t,0)) B.column 0 := by
    have ha : AnalyticAt ℝ (fun z : ℝ × State => B (0,z)) 0 :=
      hb.analytic.comp (f := fun z : ℝ × State => ((0:ℝ),z)) (analyticAt_const.prod analyticAt_id)
    exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h₁
  have hB := (hh _ (S.regular_B X j)).unique
    ((X.evolve_deriv_zero (corner_cube j)).self_of_nhds.congr_of_eventuallyEq
      (ht.eventually (S.first (X := X) (j := j))))
  have hC := (hh _ S.regular_C).unique
    ((hasDerivAt_const (0:ℝ) (0:State)).congr_of_eventuallyEq (ht.eventually S.last))
  rw [hB,hC,add_zero]
  rfl

end Selected
end Pack
end System
end STLC3
