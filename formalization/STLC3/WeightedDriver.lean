/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Density
public import STLC3.AnalyticResponse
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m} {a : Coeff ι}
    {w : Signal m} {X : System m}

def term (m : ℕ) : C(UnitTime,ℝ) →L[ℝ] FieldPaths m →L[ℝ] FieldPaths m := by
  letI : IsBoundedSMul C(UnitTime,ℝ) (FieldPaths m) := IsBoundedSMul.of_norm_smul_le (by
    intro f p
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    rw [ContinuousMap.smul_apply',norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm _) (p.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  letI : IsScalarTower ℝ C(UnitTime,ℝ) (FieldPaths m) := ⟨by
    intro c f p
    ext s : 1
    simp [ContinuousMap.smul_apply',smul_smul]⟩
  exact ContinuousLinearMap.lsmul ℝ (E := FieldPaths m) (C(UnitTime,ℝ))


def total {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : ι → E →L[ℝ] H) : E →L[ℝ] H := ∑ i, f i

lemma total_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : ι → E →L[ℝ] H) (x : E) :
    total f x = ∑ i, f i x := sum_apply _ _ _

def driver (hv : ∀ i, InCube (v i)) : Coeff ι →L[ℝ] Driver m :=
  total (E := Coeff ι) (H := Driver m) fun i => ((ContinuousLinearMap.compL ℝ (FieldPaths m) (FieldPaths m) PathSpace)
    (Signal.constant _ (hv i)).driver).comp ((term m).comp (ContinuousLinearMap.proj i))

lemma driver_sum (hv : ∀ i, InCube (v i)) (a : Coeff ι) (p : FieldPaths m) :
    driver hv a p = ∑ i, (Signal.constant _ (hv i)).driver (a i • p) := by
  rw [driver,total_apply,sum_apply]
  rfl

lemma driver_eval (hv : ∀ i, InCube (v i)) (a : Coeff ι) (p : FieldPaths m) (s : UnitTime) :
    driver hv a p s = ∫ r in (0:ℝ)..s.val,
      ∑ i, atTime a i r • combine (v i) (p (projIcc 0 1 zero_le_one r)) := by
  have he (i : ι) (r : ℝ) :
      (Signal.constant _ (hv i)).integrand (a i • p) r =
        atTime a i r • combine (v i) (p (projIcc 0 1 zero_le_one r)) := by
    rw [Signal.integrand,ContinuousMap.smul_apply',combine_smul]
    rfl
  have hi := fun i (_ : i ∈ Finset.univ) => (Signal.constant _ (hv i)).int_to (a i • p) s
  simp only [driver_sum,ContinuousMap.sum_apply,Signal.driver_eval,← he]
  exact (intervalIntegral.integral_finsetSum hi).symm

def Realizes (v : ι → Input m) (a : Coeff ι) (w : Signal m) :=
  ∀ s ∈ UnitTime, ∀ p : FieldList m, density a s • combine (w (Clock.time (density a) s)) p =
    ∑ i, atTime a i s • combine (v i) p

lemma clock_mem (ha : Nonnegative a) :
    MapsTo (Clock.time (density a)) UnitTime (Icc 0 (duration a)) := by
  have hm := Clock.mono (continuous_density a) (density_nonneg ha)
  exact fun _ hs => ⟨by simpa using hm hs.1,hm hs.2⟩

def pull {b : State} {q : ℝ → State} (ha : Nonnegative a)
    (hq : X.Solves w.val b (duration a) q) : PathSpace where
  toFun s := q (Clock.time (density a) s.val)
  continuous_toFun := hq.continuousOn.comp_continuous
    ((continuous_iff_continuousAt.mpr fun s => (Clock.derivative (continuous_density a) s).continuousAt).comp
      continuous_subtype_val) (fun s => clock_mem ha s.property)

variable {q : ℝ → State} {b : State}

lemma pull_norm (ha : Nonnegative a) (hq : X.Solves w.val b (duration a) q)
    (h : ∀ t ∈ Icc 0 (duration a), ‖q t - b‖ ≤ X.region.M * t) :
    ‖pull ha hq‖ ≤ ‖b‖ + X.region.M * duration a := by
  have hm := X.region.Mpos
  have ht := duration_nonneg ha
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have hi := clock_mem ha s.property
  exact (norm_le_norm_sub_add _ b).trans (by
    change ‖q (Clock.time (density a) s.val) - b‖ + ‖b‖ ≤ _
    linarith only [h _ hi,mul_le_mul_of_nonneg_left hi.2 hm.le])

theorem pull_integral (hv : ∀ i, InCube (v i)) (ha : Nonnegative a) (hw : Realizes v a w)
    (hq : X.Solves w.val b (duration a) q)
    (hb : ∀ t ∈ Icc 0 (duration a), ‖q t‖ ≤ X.region.r)
    {p : FieldPaths m} (hp : ∀ s, p s = X.fields (pull ha hq s)) :
    pull ha hq - driver hv a p = System.constantPath b := by
  ext s : 1
  let g := fun t => X.velocity (w t) (q t)
  have he := hq.integral X.region (w.admissible _) hb
    (left_mem_Icc.mpr (duration_nonneg ha)) (clock_mem ha s.property)
  rw [hq.initial] at he
  have hu : driver hv a p s = ∫ r in (0:ℝ)..Clock.time (density a) s.val, g r := by
    rw [driver_eval,← Clock.change (continuous_density a) (density_nonneg ha)]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ UnitTime := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) s.property ht
    dsimp only
    rw [← hw t ht',projIcc_of_mem _ ht',hp]
    rfl
  change q (Clock.time (density a) s.val) - driver hv a p s = b
  rw [hu]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

end Motion
end STLC3
