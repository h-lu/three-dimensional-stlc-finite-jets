/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalPack
public import STLC3.SplitBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

/-- An analytic family up to a scalar which is independent of the
box variable, with no boundedness requirement on this scalar. -/
def Bulk (u : Ultrafilter α) (f : α × V → ℝ) :=
  ∃ k : α → ℝ, ∃ g, Pack u g ∧ ∀ᶠ z in box u V, f z = k z.1 * g z

lemma bulk (h : Pack u f) : Bulk u f :=
  ⟨fun _ => 1,_,h,Eventually.of_forall fun _ => (one_mul _).symm⟩

namespace Bulk

lemma scalar (u : Ultrafilter α) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : α → ℝ) : Bulk u (fun z : α × V => a z.1) :=
  ⟨a,_,pack_const u V 1,Eventually.of_forall fun _ => (mul_one _).symm⟩

lemma congr (h : Bulk u f) (he : f =ᶠ[box u V] g) : Bulk u g := by
  obtain ⟨k,w,hw,he'⟩ := h
  exact ⟨k,w,hw,he.symm.trans he'⟩

lemma mul (h : Bulk u f) (h' : Bulk u g) : Bulk u (fun z => f z * g z) := by
  obtain ⟨a,v,hv,he⟩ := h
  obtain ⟨b,w,hw,he'⟩ := h'
  refine ⟨fun i => a i * b i,_,hv.mul hw,?_⟩
  filter_upwards [he,he'] with z hz hz'
  rw [hz,hz',mul_mul_mul_comm]

lemma project (h : Pack u f) (ha : ∀ᶠ i in u, |a i| ≤ |b i|) :
    ∃ w, Pack u w ∧ ∀ᶠ z in box u V, a z.1*f z = b z.1*w z := by
  have hh : ∀ᶠ i in u, |a i/b i| ≤ 1 := by
    filter_upwards [ha] with i hi
    by_cases h : b i = 0
    · simp [h]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr h),one_mul]
    exact hi
  refine ⟨_,(pack_scalar V (a := fun i => a i / b i) hh).mul h,?_⟩
  filter_upwards [tendsto_fst.eventually ha] with z hz
  by_cases h : b z.1 = 0
  · simp [h] at hz
    simp [h,hz]
  field_simp

lemma add (h : Bulk u f) (h' : Bulk u g) : Bulk u (fun z => f z + g z) := by
  obtain ⟨a,v,hv,he⟩ := h
  obtain ⟨b,w,hw,he'⟩ := h'
  let c := fun i => max |a i| |b i|
  obtain ⟨V',hV,hV'⟩ := project (a := a) (b := c) hv (Eventually.of_forall fun _ =>
    (le_max_left _ _).trans (le_abs_self _))
  obtain ⟨W',hW,hW'⟩ := project (a := b) (b := c) hw (Eventually.of_forall fun _ =>
    (le_max_right _ _).trans (le_abs_self _))
  refine ⟨c,_,hV.add hW,?_⟩
  filter_upwards [he,he',hV',hW'] with z hz hz' h₁ h₂
  rw [hz,hz',h₁,h₂,mul_add]

lemma sub (h : Bulk u f) (h' : Bulk u g) : Bulk u (fun z => f z - g z) :=
  (h.add ((scalar u V (fun _ => -1)).mul h')).congr
    (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])

lemma comp (h : Bulk u f) {v : α × H → V} (hv : Pack u v)
    (ht : Tendsto v (box u H) (𝓝 0)) : Bulk u (fun z => f (z.1,v z)) := by
  obtain ⟨k,g,hg,he⟩ := h
  have hs : Tendsto (fun z : α × H => (z.1,v z)) (box u H) (box u V) :=
    tendsto_fst.prodMk ht
  exact ⟨k,_,pack_comp hg hv ht,hs.eventually he⟩

end Bulk
end Tame.Preparation
end STLC3
