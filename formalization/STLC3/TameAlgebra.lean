/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameRel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {α : Type*} {l : Filter α} {K : Base l}

lemma Base.Tuple.congr {x y : α → E} (h : K.Tuple x) (he : x =ᶠ[l] y) : K.Tuple y :=
  fun L => K.congr (h L) (he.mono fun _ ha => congrArg L ha)

lemma Base.lt (K : Base l) {a b : α → ℝ} (ha : K.known a) (hb : K.known b) :
    Fixed l (fun x => a x < b x) := by
  rcases K.dichotomy hb ha with hh|hh
  · exact ⟨False,hh.mono fun _ hx => propext (iff_false_intro hx.not_gt)⟩
  exact ⟨True,hh.mono fun _ hx => propext (iff_true_intro hx)⟩

lemma Base.le (K : Base l) {a b : α → ℝ} (ha : K.known a) (hb : K.known b) :
    Fixed l (fun x => a x ≤ b x) := by
  simpa only [not_lt] using (K.lt hb ha).map Not

lemma Base.eq (K : Base l) {a b : α → ℝ} (ha : K.known a) (hb : K.known b) :
    Fixed l (fun x => a x = b x) := by
  simpa only [le_antisymm_iff] using (K.le ha hb).map₂ (K.le hb ha) And

lemma Base.Tuple.eq [FiniteDimensional ℝ E] {x y : α → E} (hx : K.Tuple x) (hy : K.Tuple y) :
    Fixed l (fun a => x a = y a) := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L := fun i => (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  choose b hb using fun i => K.eq (hx (L i)) (hy (L i))
  refine ⟨∀ i, b i,?_⟩
  filter_upwards [eventually_all.mpr hb] with a ha
  apply propext
  exact ⟨fun he i => (ha i).mp (congrArg (L i) he),
    fun he => e.injective (funext fun i => (ha i).mpr (he i))⟩

namespace Func
variable {f g : E → F} {a b : E → ℝ}

lemma eq [FiniteDimensional ℝ F] (hf : Func f) (hg : Func g) : Rel (fun x => f x = g x) :=
  fun _ _ K _ hx => (hf K hx).eq (hg K hx)

lemma lt (ha : Func a) (hb : Func b) : Rel (fun x => a x < b x) :=
  fun _ _ K _ hx => K.lt (ha K hx).scalar (hb K hx).scalar

lemma le (ha : Func a) (hb : Func b) : Rel (fun x => a x ≤ b x) :=
  fun _ _ K _ hx => K.le (ha K hx).scalar (hb K hx).scalar

lemma add (hf : Func f) (hg : Func g) : Func (fun x => f x + g x) :=
  fun _ _ K _ hx L => K.congr (K.add (hf K hx L) (hg K hx L))
    (Eventually.of_forall fun _ => (map_add L _ _).symm)

lemma neg (hf : Func f) : Func (fun x => -f x) :=
  fun _ _ K _ hx L => K.congr (K.neg (hf K hx L))
    (Eventually.of_forall fun _ => (map_neg L _).symm)

lemma sub (hf : Func f) (hg : Func g) : Func (fun x => f x - g x) :=
  by simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul (ha : Func a) (hf : Func f) : Func (fun x => a x • f x) :=
  fun _ _ K _ hx L => K.congr (K.mul (ha K hx).scalar (hf K hx L))
    (Eventually.of_forall fun _ => (map_smul L _ _).symm)

lemma mul (ha : Func a) (hb : Func b) : Func (fun x => a x*b x) := ha.smul hb

lemma inv (ha : Func a) : Func (fun x => (a x)⁻¹) :=
  fun _ _ K _ hx => K.tuple_scalar (K.inv (ha K hx).scalar)

lemma div (ha : Func a) (hb : Func b) : Func (fun x => a x/b x) :=
  fun _ _ K _ hx => K.tuple_scalar (K.div (ha K hx).scalar (hb K hx).scalar)

lemma abs (ha : Func a) : Func (fun x => |a x|) :=
  fun _ _ K _ hx => K.tuple_scalar (K.abs (ha K hx).scalar)

lemma pow (ha : Func a) (n : ℕ) : Func (fun x => a x^n) :=
  fun _ _ K _ hx => K.tuple_scalar (K.pow (ha K hx).scalar _)

lemma ite {P : E → Prop} [DecidablePred P] (h : Rel P) (hf : Func f) (hg : Func g) :
    Func (fun x => if P x then f x else g x) := by
  intro α l K x hx
  obtain ⟨b,hb⟩ := h K hx
  by_cases he : b
  · exact (hf K hx).congr (hb.mono fun _ ha => (ite_eq_left (ha.mpr he)).symm)
  exact (hg K hx).congr (hb.mono fun _ ha => (ite_eq_right (mt ha.mp he)).symm)

end Func
end Tame
end STLC3
