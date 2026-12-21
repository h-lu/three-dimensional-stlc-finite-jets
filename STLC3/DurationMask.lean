/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.KernelTest
public import STLC3.Critical

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Quadratic Module

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → Times n} {v : Times n}

def mask (t : Times n) : Times n →L[ℝ] Times n :=
  ContinuousLinearMap.pi (fun j => t j • ContinuousLinearMap.proj j)

lemma mask_apply (t v : Times n) (j : Fin n) : mask t v j = t j * v j := rfl

lemma active_iff {t : Times n} : Active t v ↔ ∃ w, mask t w = v := by
  constructor
  · intro h
    refine ⟨fun j => v j / t j,?_⟩
    funext j
    rw [mask_apply]
    by_cases ht : t j = 0
    · simp [ht,h j ht]
    exact mul_div_cancel₀ _ ht
  · rintro ⟨w,rfl⟩ j hj
    rw [mask_apply,hj,zero_mul]

lemma mask_family (ht : AnalyticAt ℝ t 0) : LinearFamily (fun z => mask (t z)) := by
  intro u hu
  apply AnalyticAt.pi (f := fun j z => t z j * u z j)
  intro j
  let hp := (ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ)
  exact ((hp.analyticAt _).comp ht).fun_mul ((hp.analyticAt _).comp hu)

theorem active_test {B : E → Times n →L[ℝ] ℝ}
    (ht : AnalyticAt ℝ t 0) (hb : LinearFamily B) :
    FiniteTest (fun z => ∀ v, Active (t z) v → B z v = 0) := by
  let b := finBasis ℝ (Times n)
  have hm := mask_family ht
  apply (FiniteTest.all (R := fun i z => B z (mask (t z) (b i)) = 0)
    (fun i => FiniteTest.eq (hb _ (hm (fun _ => b i) analyticAt_const)) analyticAt_const)).congr
  refine Eventually.of_forall fun z => ⟨?_,?_⟩
  · intro h v hv
    obtain ⟨w,rfl⟩ := active_iff.mp hv
    have he : ((B z).comp (mask (t z))).toLinearMap = 0 := b.ext (fun i => h i)
    exact DFunLike.congr_fun he w
  · exact fun h i => h _ (active_iff.mpr ⟨b i,rfl⟩)

theorem active_kernel_test {A : E → Times n →L[ℝ] Plane} {Q : E → Form (Times n)}
    (ht : AnalyticAt ℝ t 0) (ha : LinearFamily A) (hq : BilinearFamily Q) :
    FiniteTest (fun z => ∀ v, Active (t z) v → A z v = 0 → 0 ≤ Q z v v) := by
  have hm := mask_family ht
  apply (Quadratic.finite (A := fun z => (A z).comp (mask (t z)))
    (Q := fun z => (Q z).bilinearComp (mask (t z)) (mask (t z)))
    (fun _ h => ha _ (hm _ h)) (fun _ _ h h' => hq _ _ (hm _ h) (hm _ h'))).congr
  refine Eventually.of_forall fun z => ⟨?_,?_⟩
  · intro h v hv
    obtain ⟨w,rfl⟩ := active_iff.mp hv
    exact h w
  · exact fun h w => h _ (active_iff.mpr ⟨w,rfl⟩)

def chargeMap (ρ : Times n) : Times n →L[ℝ] ℝ :=
  ∑ j, ρ j • (ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ)

lemma chargeMap_apply (ρ v : Times n) : chargeMap ρ v = charge ρ v := by
  simp [chargeMap,charge]

lemma charge_family {ρ : E → Times n} (h : AnalyticAt ℝ ρ 0) :
    LinearFamily (fun z => chargeMap (ρ z)) := by
  intro u hu
  simp only [chargeMap_apply,charge]
  apply Finset.analyticAt_fun_sum (f := fun j z => ρ z j * u z j)
  intro j _
  let P := (ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ)
  exact ((P.analyticAt _).comp h).fun_mul ((P.analyticAt _).comp hu)

end Times
end STLC3
