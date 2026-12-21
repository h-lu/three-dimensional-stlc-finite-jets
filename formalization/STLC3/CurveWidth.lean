/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β : Type} {u : Ultrafilter α} {v : Ultrafilter β}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : (α × β) × V → ℝ} {p : (α × β) × V → E}
    {q : (α × β) × V → H} {d e : α → ℝ}
    {a b c : α × β → ℝ} {M : α → ℝ} {C : ℝ}

/-- Choose the curve, then let the radius tend to its prescribed limit. -/
def tower (u : Ultrafilter α) (v : Ultrafilter β) : Ultrafilter (α × β) :=
  u.bind fun i => v.map (Prod.mk i)

lemma tower_iff {P : α × β → Prop} :
    (∀ᶠ z in tower u v, P z) ↔ ∀ᶠ i in u, ∀ᶠ r in v, P (i,r) := Iff.rfl

lemma tower_left (u : Ultrafilter α) (v : Ultrafilter β) :
    Tendsto Prod.fst (tower u v : Filter (α × β)) (u : Filter α) :=
  fun _ h => tower_iff.mpr ((eventually_mem_set.mpr h).mono fun _ hi =>
    Eventually.of_forall fun _ => hi)

lemma tower_right (u : Ultrafilter α) (v : Ultrafilter β) :
    Tendsto Prod.snd (tower u v : Filter (α × β)) (v : Filter β) :=
  fun _ h => tower_iff.mpr (Eventually.of_forall fun _ => h)

def fibre (p : (α × β) × V → E) (i : α) (z : β × V) := p ((i,z.1),z.2)

def zoom (d : α → ℝ) (p : (α × β) × V → E) (z : (α × β) × V) :=
  p (z.1,d z.1.1 • z.2)

def OnCurves (u : Ultrafilter α) (v : Ultrafilter β) (P : (α × β) × V → Prop) :=
  ∀ᶠ i in u, ∀ᶠ z in box v V, P ((i,z.1),z.2)

lemma spread {P : (α × β) × V → Prop} (hd : ∀ i, 0 < d i)
    (h : ∀ᶠ z in box (tower u v) V, P (z.1,d z.1.1 • z.2)) : OnCurves u v P := by
  obtain ⟨r,hr,hb⟩ := box_bound h
  filter_upwards [tower_iff.mp hb] with i hi
  apply box_of_bound (d i*r) (mul_pos (hd _) hr)
  filter_upwards [hi] with t ht x hx
  have hl : ‖(d i)⁻¹ • x‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hd _).le),inv_mul_lt_iff₀ (hd _)]
    exact hx
  simpa only [smul_inv_smul₀ (hd _).ne'] using ht _ hl

lemma narrow {P : (α × β) × V → Prop} (h : OnCurves u v P) (hd : ∀ i, 0 < d i) :
    ∃ e : α → ℝ, (∀ i, 0 < e i) ∧ (∀ i, e i ≤ d i) ∧
      ∀ᶠ z in box (tower u v) V, P (z.1,e z.1.1 • z.2) := by
  classical
  have hh (i : α) : ∃ r : ℝ, 0 < r ∧ r ≤ d i ∧
      ((∀ᶠ z in box v V, P ((i,z.1),z.2)) →
        ∀ᶠ t in v, ∀ x : V, ‖x‖ < r → P ((i,t),x)) := by
    by_cases h : ∀ᶠ z in box v V, P ((i,z.1),z.2)
    · obtain ⟨r,hr,he⟩ := box_bound h
      exact ⟨min r (d i),lt_min hr (hd _),min_le_right _ _,fun _ =>
        he.mono fun _ ht x hx => ht x (lt_min_iff.mp hx).1⟩
    exact ⟨d i,hd _,le_rfl,fun ht => (h ht).elim⟩
  choose e he he' hg using hh
  refine ⟨e,he,he',box_of_bound 1 one_pos (tower_iff.mpr ?_)⟩
  filter_upwards [h] with i hi
  filter_upwards [hg i hi] with t ht x hx
  apply ht
  rw [norm_smul,Real.norm_of_nonneg (he i).le]
  exact mul_lt_of_lt_one_right (he _) hx

end Tame.Preparation
end STLC3
