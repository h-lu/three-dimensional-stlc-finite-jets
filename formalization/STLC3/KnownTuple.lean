/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticBase
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l}
    {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Base
open Module
variable {u : α → E} {v : α → H} {p : E}

def Tuple (K : Base l) (u : α → E) := ∀ L : E →L[ℝ] ℝ, K.known (fun x => L (u x))

omit [FiniteDimensional ℝ E] in
lemma tuple_const (K : Base l) (p : E) : K.Tuple (fun _ => p) :=
  fun _ => K.const _

lemma tuple_scalar {f : α → ℝ} (K : Base l) (hf : K.known f) : K.Tuple f := by
  intro L
  apply K.congr (K.mul hf (K.const (L 1)))
  exact Eventually.of_forall fun x => by
    change f x • L 1 = _
    rw [← map_smul,smul_eq_mul,mul_one]

lemma Tuple.scalar {f : α → ℝ} (h : K.Tuple f) : K.known f :=
  h (ContinuousLinearMap.id ℝ ℝ)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
lemma Tuple.linear (h : K.Tuple u) (L : E →L[ℝ] H) : K.Tuple (fun x => L (u x)) :=
  fun M => h (M.comp L)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
lemma Tuple.prod (h : K.Tuple u) (h' : K.Tuple v) :
    K.Tuple (fun x => (u x,v x)) := by
  intro L
  apply K.congr (K.add (h (L.comp (ContinuousLinearMap.inl ℝ E H)))
    (h' (L.comp (ContinuousLinearMap.inr ℝ E H))))
  exact Eventually.of_forall fun x => by
    simp only [ContinuousLinearMap.comp_apply,← map_add]
    simp

lemma Tuple.call (h : K.Tuple u) (ht : Tendsto u l (𝓝 p))
    {F : E → ℝ} (hf : AnalyticAt ℝ F p) : K.known (fun x => F (u x)) := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hp (i : Fin (finrank ℝ E)) : K.known (fun x => e (u x) i) :=
    h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have he := (e.continuous.tendsto p).comp ht
  have hg : AnalyticAt ℝ (fun z => F (e.symm z)) (e p) :=
    hf.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _) (e.symm_apply_apply _)
  exact K.congr (K.analytic hp he hg) (Eventually.of_forall fun x => by simp)

omit [FiniteDimensional ℝ H] in
lemma Tuple.apply (h : K.Tuple u) (ht : Tendsto u l (𝓝 p))
    {F : E → H} (hf : AnalyticAt ℝ F p) : K.Tuple (fun x => F (u x)) :=
  fun L => h.call ht ((L.analyticAt _).comp hf)

lemma tuple_pi {ι : Type} [Fintype ι] {q : ι → ℝ} {f : α → ι → ℝ} (K : Base l)
    (h : ∀ i, K.known (fun x => f x i)) (ht : Tendsto f l (𝓝 q)) : K.Tuple f :=
  fun L => K.analytic h ht (L.analyticAt _)

lemma root_pos {f : α → ℝ} (K : Base l) (h : K.known f)
    (hf : ∀ᶠ x in l, 0 < f x) (q : ℚ) : K.known (fun x => (f x) ^ (q:ℝ)) := by
  have hr := K.root q.den_pos h hf
  have hi : K.known (fun x => (f x ^ (q.den:ℝ)⁻¹)^q.num) := by
    generalize q.num = m
    cases m with
    | ofNat n => simpa using K.pow hr n
    | negSucc n => simpa [zpow_negSucc] using K.inv (K.pow hr (n+1))
  apply K.congr hi
  filter_upwards [hf] with x hx
  rw [← Real.rpow_intCast,← Real.rpow_mul hx.le,inv_mul_eq_div,← Rat.cast_def]

end Base
end Tame
end STLC3
