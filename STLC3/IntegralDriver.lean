/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Segments
public import STLC3.Superposition
public import STLC3.AnalyticInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- State path on the normalized unit interval. -/
abbrev UnitTime := Icc (0 : ℝ) 1
abbrev PathSpace := C(UnitTime, State)
abbrev FieldList (m : ℕ) := State × (Fin m → State)
abbrev FieldPaths (m : ℕ) := C(UnitTime, FieldList m)
abbrev Driver (m : ℕ) := FieldPaths m →L[ℝ] PathSpace

variable {m : ℕ}

def System.fields (X : System m) (x : State) : FieldList m :=
  (X.drift x, fun j => X.input j x)

lemma System.fields_analytic (X : System m) : AnalyticAt ℝ X.fields 0 :=
  X.drift_analytic.prod (AnalyticAt.pi X.input_analytic)

def combine (v : Input m) (f : FieldList m) := f.1 + ∑ j, v j • f.2 j

lemma combine_add (v : Input m) (f g : FieldList m) :
    combine v (f+g) = combine v f + combine v g := by
  simp only [combine, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

lemma combine_smul (v : Input m) (c : ℝ) (f : FieldList m) :
    combine v (c • f) = c • combine v f := by
  simp only [combine, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, Finset.smul_sum,
    smul_comm c]

lemma combine_bound {v : Input m} (hv : InCube v) (f : FieldList m) :
    ‖combine v f‖ ≤ (m+1:ℝ)*‖f‖ := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_fst_le f) (hv.norm_sum_le f.2
    (b := fun _ => ‖f‖) (fun i => (norm_le_pi_norm _ i).trans (norm_snd_le _)))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

namespace Signal
variable (w : Signal m)

def dilate (T : ℝ) : Signal m where
  val := fun s => w (T*s)
  measurable := w.measurable.comp (measurable_const.mul measurable_id)
  cube := fun _ => w.cube _

def integrand (p : FieldPaths m) (t : ℝ) : State :=
  combine (w t) (p (projIcc (0 : ℝ) 1 zero_le_one t))

lemma integrand_bound (p : FieldPaths m) (t : ℝ) :
    ‖w.integrand p t‖ ≤ (m+1:ℝ)*‖p‖ :=
  (combine_bound (w.cube t) _).trans (mul_le_mul_of_nonneg_left
    (p.norm_coe_le_norm _) (by positivity))

lemma integrand_int (p : FieldPaths m) : IntervalIntegrable (w.integrand p) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  apply IntegrableOn.of_bound measure_Icc_lt_top _ ((m+1:ℝ)*‖p‖)
  · exact Eventually.of_forall (w.integrand_bound p)
  · have hp := p.continuous.comp (show Continuous (projIcc (0:ℝ) 1 zero_le_one) from continuous_projIcc)
    exact (hp.fst.measurable.add (Finset.measurable_fun_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp w.measurable).smul ((continuous_apply j).comp hp.snd).measurable))).aestronglyMeasurable

lemma int_to (p : FieldPaths m) (s : UnitTime) :
    IntervalIntegrable (w.integrand p) volume 0 s.val :=
  subinterval (w.integrand_int p) (left_mem_Icc.mpr zero_le_one) s.property

def op (p : FieldPaths m) : PathSpace where
  toFun s := ∫ r in (0 : ℝ)..s.val, w.integrand p r
  continuous_toFun := by
    have h := intervalIntegral.continuousOn_primitive_interval' (w.integrand_int p) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact h.domRestrict

def linear : FieldPaths m →ₗ[ℝ] PathSpace where
  toFun := w.op
  map_add' p q := by
    ext s : 1
    change (∫ r in (0:ℝ)..s.val, w.integrand (p+q) r) = _ + _
    have h : w.integrand (p+q) = w.integrand p + w.integrand q :=
      funext (fun t => combine_add _ _ _)
    rw [h]
    exact intervalIntegral.integral_add (w.int_to p s) (w.int_to q s)
  map_smul' c p := by
    ext s : 1
    have h : w.integrand (c • p) = c • w.integrand p :=
      funext (fun t => combine_smul _ _ _)
    change (∫ r in (0:ℝ)..s.val, w.integrand (c • p) r) = c • _
    rw [h]
    exact intervalIntegral.integral_smul c _

lemma linear_bound (p : FieldPaths m) : ‖w.linear p‖ ≤ (m+1:ℝ)*‖p‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := s.val) (f := w.integrand p) (fun t _ => w.integrand_bound p t)).trans ?_
  rw [sub_zero, abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_right (by positivity) s.property.2

/-- A measurable control defines a linear operator on continuous lists of field
values. The operator norm is uniformly bounded independently of the control. -/
def driver : Driver m := w.linear.mkContinuous _ w.linear_bound

lemma driver_norm : ‖w.driver‖ ≤ (m+1:ℝ) :=
  w.linear.mkContinuous_norm_le (by positivity) w.linear_bound

lemma driver_eval (p : FieldPaths m) (s : UnitTime) :
    w.driver p s = ∫ r in (0:ℝ)..s.val, w.integrand p r := rfl

end Signal
end STLC3
