/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowBlock
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AxisChoice
open MonotoneChart
variable {m : ℕ} {X : System m} {i j : Label m} {v : Input m} {e w : State}
    {J : Axis} {k : ℕ} {F : Frame}


lemma small_span (x y : State) : Submodule.span ℝ {x,y} ≠ ⊤ := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({x,y} : Finset State)
  have hh := Finset.card_insert_le x ({y} : Finset State)
  rw [Finset.card_singleton] at hh
  have he : Module.finrank ℝ (Submodule.span ℝ {x,y}) ≤ 2 := by
    have hc : (↑({x,y} : Finset State) : Set State) = {x,y} := by ext; simp
    rw [← hc]
    exact h.trans hh
  intro ht
  rw [ht,finrank_top] at he
  simp [State] at he

def inputs (X : System m) : Set (Input m) := range corner ∪ X.still

instance (X : System m) : Finite ↥(inputs X) :=
  ((Set.finite_range corner).union (Set.toFinite X.still)).to_subtype

def residual (X : System m) (i : Label m) (v : Input m) (J : Axis) (s : ℝ) : State :=
  let q := flow X i 0 s
  J (X.vertex i q) • X.velocity v q - J (X.velocity v q) • X.vertex i q

lemma along_axis (X : System m) (i : Label m) : AnalyticAt ℝ (flow X i 0) 0 :=
  X.evolve_comp_analytic (corner_cube i) analyticAt_id analyticAt_const rfl rfl

lemma flow_zero (X : System m) (i : Label m) : flow X i 0 0 = 0 :=
  X.evolve_zero_time.self_of_nhds _

lemma analytic (X : System m) (i : Label m) (v : Input m) (J : Axis) :
    AnalyticAt ℝ (residual X i v J) 0 := by
  have ha := (X.velocity_analytic v).comp_of_eq (along_axis X i) (flow_zero X i)
  have he := (X.velocity_analytic (corner i)).comp_of_eq (along_axis X i) (flow_zero X i)
  exact (((J.analyticAt _).comp he).fun_smul ha).fun_sub
    (((J.analyticAt _).comp ha).fun_smul he)

lemma vanishes (hh : Leading k (residual X i v J) w) : J w = 0 := by
  have he := hh.clm (A := fun _ => J) analyticAt_const
  refine he.unique ((Leading.zero k).congr ?_)
  filter_upwards with s
  simp only [residual,map_sub,map_smul,smul_eq_mul]
  ring

/-- The selected vertical direction misses the leading two-plane,
when the field has nonzero class modulo the fast direction. -/
def Good (X : System m) (i : Label m) (v : Input m) (e : State) :=
  X.vertex i 0 ≠ 0 → ∃ J : Axis, J (X.vertex i 0) ≠ 0 ∧
    ((∀ᶠ s in 𝓝 0, residual X i v J s = 0) ∨
      ∃ k w, Leading k (residual X i v J) w ∧ w ≠ 0 ∧
        e ∉ Submodule.span ℝ {X.vertex i 0,w})

lemma avoid (X : System m) (i : Label m) (v : Input m) :
    ∃ H : Submodule ℝ State, H ≠ ⊤ ∧ ∀ e ∉ H, Good X i v e := by
  by_cases hi : X.vertex i 0 = 0
  · exact ⟨_,small_span 0 0,fun _ _ h => (h hi).elim⟩
  let J : Axis := innerSL ℝ (X.vertex i 0)
  have hj : J (X.vertex i 0) ≠ 0 := inner_self_ne_zero.mpr hi
  by_cases he : ∀ᶠ s in 𝓝 0, residual X i v J s = 0
  · exact ⟨_,small_span 0 0,fun _ _ _ => ⟨J,hj,.inl he⟩⟩
  obtain ⟨k,w,hw,h⟩ := Leading.exists_of_nonzero (analytic X i v J) he
  exact ⟨_,small_span (X.vertex i 0) w,fun _ hh _ => ⟨J,hj,.inr ⟨k,w,h,hw,hh⟩⟩⟩

end AxisChoice
end STLC3
