/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι γ : Type} {u : Ultrafilter α} {b : ι → α → ℝ} {g : α → ℝ}
    {l : Filter γ} {K : Base l} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : γ → V} {f h : γ → ℝ}

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : γ → α} {p : α → E} {T H δ : α → ℝ}
    {w v : γ → ℝ}

/-- The centre is fixed while the extra variables vary. -/
structure Slide (u : Ultrafilter α) (K : Base l) (z : γ → V) (x : γ → α) : Prop where
  limit : Tendsto x l (u : Filter α)
  known : ∀ c : α → ℝ, K.known (c ∘ x)
  small : Tendsto z l (𝓝 0)

namespace Slide
variable (D : Slide u K z x)
include D

omit [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma map (p : α → P) : Slide (u.map p) K z (p ∘ x) :=
  ⟨(tendsto_map.comp D.limit),fun c => D.known (c ∘ p),D.small⟩

lemma scalar {c : α → ℝ} {C : ℝ} (h : ∀ᶠ a in u, |c a| ≤ C) :
    Form K z (c ∘ x) := by
  obtain ⟨a,ha⟩ := K.limit (D.known c) (D.limit.eventually h)
  exact Form.scalar D.small (D.known c) ha

lemma apply {s : Finset ι} {y : γ → α} (h : Transport u b g s)
    (h' : ∀ i ∈ s, Relative K z (b i ∘ x) (b i ∘ y)) :
    Relative K z (g ∘ x) (g ∘ y) :=
  h D.limit D.known D.small h'

lemma shift (hf : Form K z w) (hw : Tendsto w l (𝓝 0))
    {a d : α → ℝ} (ha : ∀ᶠ i in u, |d i| ≤ |a i|) :
    Relative K z (a ∘ x) (fun i => a (x i)+d (x i)*w i) := by
  have hh : ∀ᶠ i in u, |d i / a i| ≤ 1 := by
    filter_upwards [ha] with i hi
    by_cases h : a i = 0
    · simp [h]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr h),one_mul]
    exact hi
  have hb := D.scalar (c := fun i => d i / a i) hh
  obtain ⟨c,hc⟩ := hb.limit
  refine ⟨_,(Form.const K D.small 1).add (hb.mul hf),?_,?_⟩
  · simpa using (hc.mul hw).const_add 1
  filter_upwards [D.limit.eventually ha] with i hi
  dsimp
  by_cases h : a (x i) = 0
  · simp [h] at hi
    simp [h,hi]
  field_simp

end Slide

/-- The time centre avoids the limits of all graphs from the base.
The width can be fixed before taking the small-scale limit. -/
def FreeTime (u : Ultrafilter α) (p : α → E) (T δ : α → ℝ) :=
  ∀ c : E → ℝ, Func c → ∀ᶠ a in u, |δ a| ≤ |T a - c (p a)|

lemma FreeTime.relative (h : FreeTime u p T δ) (D : Slide u K z x)
    (hf : Form K z w) (hw : Tendsto w l (𝓝 0)) {B : E × ℝ → ℝ} (hb : Func B) :
    Relative K z (fun i => B (p (x i),T (x i)))
      (fun i => B (p (x i),T (x i)+δ (x i)*w i)) := by
  let t := fun a => (p a,T a)
  let t' := fun i => (p (x i),T (x i)+δ (x i)*w i)
  obtain ⟨s,hs⟩ := Last.transport (u.map t) hb
  apply (D.map t).apply (y := t') hs
  rintro ⟨_|_,c,hc⟩ _
  · exact Relative.refl K D.small _
  apply (D.shift hf hw (a := fun a => T a - c (p a)) (d := δ) (h c hc)).congr
    EventuallyEq.rfl
  exact Eventually.of_forall fun i => by
    simp only [read,Function.comp_apply,t',ite_true]
    ring

end Tame.Preparation
end STLC3
