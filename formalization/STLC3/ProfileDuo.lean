/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MassMotion
public import STLC3.FiniteMenus
public import STLC3.ReferencePiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

/-- E can be fast. W must vanish at the origin. -/
structure Duo (X : System n) where
  u : Input n
  v : Input n
  first : InCube u
  second : InCube v
  fast : Bool
  slow : fast = false → X.velocity u 0 = 0
  zero : X.velocity v 0 = 0

namespace Duo

variable (D : Duo X)

def fields (i : Bool) := if i then D.v else D.u
lemma cube (i : Bool) : InCube (D.fields i) := by
  cases i
  · exact D.first
  · exact D.second

def capacity (x : State) := if D.fast then ‖x‖ else 1
lemma capacity_nn (x : State) : 0 ≤ D.capacity x := by
  unfold capacity
  split <;> positivity

abbrev Parameters (M : Pattern) := M.Space × ℝ × ℝ

/-- A compact profile for two components. The factor ρ² ‖x‖
is supplied separately by Formula.test. -/
def formula (M : Pattern) : Formula (Parameters M) Bool where
  box := M.domain ×ˢ UnitTime ×ˢ UnitTime
  compact := M.compact.prod (isCompact_Icc.prod isCompact_Icc)
  tame := (M.tame.comp Func.fst).and
    (((tame_interval 0 1).comp (Func.fst.comp Func.snd)).and
     ((tame_interval 0 1).comp (Func.snd.comp Func.snd)))
  nonempty := M.nonempty.prod ((nonempty_Icc.mpr zero_le_one).prod (nonempty_Icc.mpr zero_le_one))
  left := fun i z => if i then z.1.2.2 else
    if D.fast then 0 else z.1.2.1 * M.value (z.1.1,z.2)
  right := fun i z => if i then 0 else if D.fast then M.value (z.1.1,z.2) else 0
  regular := by
    intro p hp
    have h (s : UnitTime) : AnalyticAt ℝ (fun z : Parameters M × ℝ => M.value (z.1.1,z.2))
        (p,s.val) :=
      (M.analytic hp.1 _ s.property).comp_of_eq
        (((analytic_fst _).comp (analytic_fst _)).prod (analytic_snd _)) rfl
    constructor <;> intro i s <;> cases i
    · cases D.fast <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact ((analytic_fst _).comp ((analytic_snd _).comp (analytic_fst _))).fun_mul (h s)
      exact analyticAt_const
    · exact (analytic_snd _).comp ((analytic_snd _).comp (analytic_fst _))
    · cases D.fast <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact analyticAt_const
      exact h s
    · exact analyticAt_const

theorem profile_slow (M : Pattern) : (D.formula M).Slow X D.fields := by
  intro i
  cases i
  · cases h : D.fast
    · exact Or.inl (D.slow h)
    exact Or.inr (by simp [formula,h])
  exact Or.inl D.zero

def test (M : Pattern) : Move := (D.formula M).test D.cube X

lemma menu (M : Pattern) (Z : Axis) (μ : ℝ) : Pieces X Z μ (D.test M) :=
  .profile (D.formula M) _ (D.profile_slow M)


lemma cap_test {t : ℝ} (ht : 0 ≤ t) (M : Pattern) (x y : State) :
    (D.formula M).capped.relation D.cube X (t,x,y) ↔ D.test M (t,x,y) := by
  refine ⟨?_,(D.formula M).subset D.cube X _⟩
  rintro ⟨⟨p,l,ρ⟩,hp,he⟩
  refine ⟨p,hp.1,ρ,abs_le.mpr hp.2.2,t*l,⟨mul_nonneg ht hp.2.1.1,
    mul_le_of_le_one_right ht hp.2.1.2⟩,?_⟩
  rw [Device.run,Formula.cap_eq] at he
  exact he

lemma bound (M : Pattern) (Z : Axis) : ∃ C r, (D.test M).Bound X Z 0 C r := by
  obtain ⟨C,r,hc⟩ := (D.formula M).capped.cost D.cube X Z
  exact ⟨C,r,hc.congr fun ht _ => D.cap_test ht.1 _ _ _⟩

lemma idle (M : Pattern) : ∀ᶠ x in 𝓝 (0:State), ∀ t, 0 ≤ t → D.test M (t,x,x) := by
  filter_upwards [(D.formula M).capped.idle_run D.cube X] with x hx t ht
  exact (D.cap_test ht M _ _).mp (hx t)

end Duo
end Comparison
end STLC3
